import Zlib.Proof.DeflateBlocksFastNil
import Zlib.Proof.DeflateBlocksFastLit

/-!
# `deflate_fast` emission with `lookahead < MIN_MATCH` (`Zlib.Proof.DeflateBlocksFastShort`)

No `INSERT_STRING`, `hash_head` stays `NIL` so `longest_match` is skipped, and `match_length ≤ 2`
(`DeflateStateInv`: `3 ≤ match_length → match_available = 1`, while `DeflateFastPre` has
`match_available = 0`), so the literal arm runs. Reduces `FastEmitAfterNilVCS` to its
`lookahead ≥ 3` case `FastEmitLook3VCS`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def fastEAT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastEA prog gEnv m0 os0 insInv insMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

def fastEBT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastEB prog gEnv m0 os0 insInv insMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

def fastEBC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : CExpr :=
  match fastEB prog gEnv m0 os0 insInv insMeas with
  | .ifStmt c _ _ => c
  | _ => .lit 0

def fastECT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastEC prog gEnv m0 os0 insInv insMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

def fastEBR (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : CExpr :=
  match fastEBC prog gEnv m0 os0 insInv insMeas with
  | .logAnd _ b => b
  | _ => .lit 0

theorem fastEA_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastEA prog gEnv m0 os0 insInv insMeas =
      .ifStmt (.binary .ge ((CExpr.var "s").arrow "lookahead") (.lit 3)) (fastEAT prog gEnv m0 os0 insInv insMeas)
        none := rfl

theorem fastEB_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastEB prog gEnv m0 os0 insInv insMeas =
      .ifStmt (.logAnd (.binary .ne (.var "hash_head") (.lit 0)) (fastEBR prog gEnv m0 os0 insInv insMeas))
        (fastEBT prog gEnv m0 os0 insInv insMeas) none := rfl

theorem fastEC_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastEC prog gEnv m0 os0 insInv insMeas =
      .ifStmt (.binary .ge ((CExpr.var "s").arrow "match_length") (.lit 3)) (fastECT prog gEnv m0 os0 insInv insMeas)
        (some (.block [huffTallyBlock, .expr (.incDec .postDec (.arrow (.var "s") "lookahead")),
          .expr (.incDec .postInc (.arrow (.var "s") "strstart"))])) := rfl

/-- Narrowed: the emission after `hash_head = NIL` when `lookahead ≥ MIN_MATCH`. -/
def FastEmitLook3VCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffMidS fastScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    r.lookup "hash_head" = some (.int .u32 0, ipTy) →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look → 3 ≤ look →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K { regs := r, stack := [], mem := m, os := os }
      [fastEA prog gEnv m0 os0 insInv insMeas, fastEB prog gEnv m0 os0 insInv insMeas,
        fastEC prog gEnv m0 os0 insInv insMeas]

theorem fastEmitAfterNil_of_look3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hL : FastEmitLook3VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FastEmitAfterNilVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 r m os n stBid flush hl1 hl2 hr0 hs0 hmid hhh hN
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨_, _, hregs, _, stBid', flush', hl1', hl2', hpre, _, ⟨look, hlk, _⟩, _⟩ := id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hregs hpre hlk
  by_cases h3 : 3 ≤ look
  · exact hL K s0 r m os n stBid flush look hl1 hl2 hr0 hs0 hmid hhh hlk h3 hN
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  -- `match_length ≤ 2`
  rcases hpre with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, _, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _,
    q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
  have hm3 := (hmatch mlS maS lkS level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).1
  have ema : maS = 0 := Option.some.inj (q4.symm.trans hma)
  have hml2 : mlS ≤ 2 := by
    rcases Nat.lt_or_ge 2 mlS with hc | hc
    · have := (hm3 (by omega)).1
      omega
    · exact hc
  obtain ⟨hml32, hml_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q2
  have hml_rd : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 mlS)) := by simpa [Sem.readVal, CTy.unqual] using hml_rd_t
  obtain ⟨_, hml_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q2
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hlk
  -- `if (s->lookahead >= MIN_MATCH)`: false
  rw [vcStmtListGen_cons_mk, fastEA_shape, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl look hlk32]
  refine vcBranch_ite_fb (fun hc => False.elim (by unfold Sem.cmpOrd at hc; simp at hc; omega)) (fun _ => ?_)
  try dsimp only
  -- `if (hash_head != NIL && …)`: false
  rw [vcStmtListGen_cons_mk, fastEB_shape, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcR_var hhh rfl Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, ipTy]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  refine vcBranch_ite_fb (fun hc => absurd hc (by decide)) (fun _ => ?_)
  refine vcBranch_zero_fb ?_
  try dsimp only
  -- `if (s->match_length >= MIN_MATCH)`: false, literal arm
  rw [vcStmtListGen_singleton_mk, fastEC_shape, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hml_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl mlS hml32]
  refine vcBranch_ite_fb (fun hc => False.elim (by unfold Sem.cmpOrd at hc; simp at hc; omega)) (fun _ => ?_)
  rw [vcStmtGen_block_cons_mk]
  refine fastLitArm_vc h userExt ffw ftfb ffp flm hl1 hl2 hmid hml_rd hml2 (fun s3 h1 h2 he => ?_)
  show K.normal (s3.exitBlock r.length 0)
  rw [SymState.exitBlock_self_bl s3 h1 h2]
  exact hN s3 h1 h2 he

/-- `deflate_fast` with the finished callees; remaining: the `lookahead ≥ 3` emission and the tail. -/
noncomputable def deflateFastSpec_closedAll4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hL : FastEmitLook3VCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateFastSpec_closedAll3 h userExt hHdrSmall insInv insMeas (fastEmitAfterNil_of_look3 h userExt _ _ _ _ hL) h3

end Zlib.Proof
