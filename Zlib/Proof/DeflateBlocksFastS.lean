import Zlib.Proof.DeflateBlocksRleS

/-!
# `deflate_fast` with the scratch-register loop invariant, and the closed rle spec
(`Zlib.Proof.DeflateBlocksFastS`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000



def fastTail0S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match deflateFastAnnS prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: t :: _) => t
  | _ => .nop

def fastTailRestS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match deflateFastAnnS prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: _ :: t) => t
  | _ => []

def fastTailS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  fastTail0S prog gEnv m0 os0 insInv insMeas :: fastTailRestS prog gEnv m0 os0 insInv insMeas

def fastRegs0S (stBid : BlockId) (flush : BitVec IntKind.i32.bits) : RegEnv :=
  [("bflush", .undef, .int .i32), ("hash_head", .undef, .typedef "IPos" (.int .u32)),
   ("flush", .int .i32 flush, .int .i32), ("s", .ptr stBid 0, huffSPtrTy)]

/-- The annotated `for (;;)` body of `deflate_fast`. -/
def fastForBodyS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match deflateFastAnnS prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: .forLoop _ _ _ b _ _ :: _) => b
  | _ => .nop

theorem deflateFastAnn_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    deflateFastAnnS prog gEnv m0 os0 insInv insMeas =
      .block (.decl { name := "hash_head", ty := .typedef "IPos" (.int .u32) } ::
        .decl { name := "bflush", ty := .int .i32 } ::
        .forLoop none none none (fastForBodyS prog gEnv m0 os0 insInv insMeas) (blockLoopInvS fastScratch prog gEnv m0 os0)
          (blockLoopMeas prog.tags) :: fastTail0S prog gEnv m0 os0 insInv insMeas ::
          fastTailRestS prog gEnv m0 os0 insInv insMeas) := rfl

/-- Narrowed obligation 1: one iteration of the `deflate_fast` loop body from an invariant state. -/
def FastBodyVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    blockLoopInvS fastScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInvS fastScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInvS fastScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, HuffBreakStateS fastScratch prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → dbK3_GM prog gEnv m0 os0 s0.mem m' stBid →
      K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (fastForBodyS prog gEnv m0 os0 insInv insMeas)

/-- Narrowed obligation 2: the statements after the loop (`insert = min(strstart, 2)`, the two
`FLUSH_BLOCK` sites, the returns), from a `break` state. -/
def FastTailVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffBreakStateS fastScratch prog gEnv m0 os0 s0 s2 →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (fastTailS prog gEnv m0 os0 insInv insMeas)

theorem deflateFastVC_ofS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hbody : FastBodyVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (htail : FastTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    DeflateFastVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  unfold DeflateFastVCS
  rw [vcFn_nonVoid rfl rfl rfl, deflateFastAnn_shapeS]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.2
  subst hargs
  dsimp only [deflateTU_fn_deflate_fast, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_forLoop_intro
  · exact ⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl⟩, stBid, flush, rfl, rfl, hp, blockPostComposes_refl, rfl,
      (fun x hx => by simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact ⟨_, _, _, rfl, rfl⟩), fun _ _ h => h⟩
  · intro n s1 hinv
    exact hbody _ _ s1 n stBid flush rfl rfl rfl rfl hinv (fun s2 h1 h2 => ⟨h1, h2⟩) (fun s2 h1 h2 => ⟨h1, h2⟩)
      (fun s2 hb => htail _ _ s2 stBid flush rfl rfl rfl rfl hb (fun rv m' os' h => h)) (fun rv m' os' h _ => h)


def fastS1S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastForBodyS prog gEnv m0 os0 insInv insMeas with
  | .block (s :: _) => s
  | _ => .nop

def fastS2S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastForBodyS prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: s :: _) => s
  | _ => .nop

def fastRest2S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match fastForBodyS prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: t) => t
  | _ => []

theorem fastForBody_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastForBodyS prog gEnv m0 os0 insInv insMeas =
      .block (fastS1S prog gEnv m0 os0 insInv insMeas :: fastS2S prog gEnv m0 os0 insInv insMeas ::
        fastRest2S prog gEnv m0 os0 insInv insMeas) := rfl

/-- Narrowed obligation 1a: the prologue `if (s->lookahead < MIN_LOOKAHEAD) { fill_window(s); ... }`. -/
def FastS1VCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    blockLoopInvS fastScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffMidS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffBreakStateS fastScratch prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → dbK3_GM prog gEnv m0 os0 s0.mem m' stBid →
      K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (fastS1S prog gEnv m0 os0 insInv insMeas)

/-- Narrowed obligation 1b: `hash_head = NIL`, `INSERT_STRING`, `longest_match`, the match / literal arms,
`if (bflush) FLUSH_BLOCK(s, 0)`, from a `HuffMid` state. -/
def FastRestVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffMidS fastScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      blockLoopMeas prog.tags s2 < n →
      blockLoopInvS fastScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → dbK3_GM prog gEnv m0 os0 s0.mem m' stBid →
      K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (fastS2S prog gEnv m0 os0 insInv insMeas :: fastRest2S prog gEnv m0 os0 insInv insMeas)

theorem fastBodyVC_ofS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (h1 : FastS1VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (h2 : FastRestVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FastBodyVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN _ hB hR
  obtain ⟨r, stk, m, os⟩ := s1
  rw [fastForBody_shapeS, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine h1 _ s0 _ n stBid flush hl1 hl2 hr0 hs0 hinv ?_ ?_ hR
  · intro s2 hl hs hmid
    refine h2 _ s0 s2 n stBid flush hl1 hl2 hr0 hs0 hmid ?_ hR
    intro s3 hl3 hs3 hm3 hi3
    show K.normal (s3.exitBlock r.length stk.length)
    rw [SymState.exitBlock_self_bl s3 (hl3.trans hl) (hs3.trans hs)]
    exact hN s3 hm3 hi3
  · intro s2 hl hs hb
    show K.onBreak (s2.exitBlock r.length stk.length)
    rw [SymState.exitBlock_self_bl s2 hl hs]
    exact hB s2 hb


/-- `deflate_fast` as a `FrozenCallSpec` from `h`, `userExt`, the two finished callees (`HdrSmallObl`),
the insert-loop annotation and the three narrowed segments. -/
noncomputable def deflateFastSpec_closedS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (h1 : FastS1VCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h2 : FastRestVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpecS h userExt (fillWindowSpec2_closed h userExt) (trFlushBlockSpecF_closed0 h userExt)
    (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas
    (deflateFastVC_ofS h userExt _ _ _ _ insInv insMeas (fastBodyVC_ofS h1 h2) h3)





def fastS1ThenS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastS1S prog gEnv m0 os0 insInv insMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem fastS1_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastS1S prog gEnv m0 os0 insInv insMeas =
      .ifStmt (.binary .lt ((CExpr.var "s").arrow "lookahead") (.paren (.binary .add (.binary .add (.lit 258) (.lit 3)) (.lit 1))))
        (fastS1ThenS prog gEnv m0 os0 insInv insMeas) none := rfl

theorem u32_262_flS :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (262 : BitVec IntKind.i32.bits))) = 262 := by
  decide

theorem vcExprR_minLookahead_flS {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i32 262) (.int .i32) { regs := r, stack := stk, mem := m, os := os } mv mh) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
      (.paren (.binary .add (.binary .add (.lit 258) (.lit 3)) (.lit 1))) K := by
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  refine ⟨by decide, ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  try unfold vcIntBinOp
  exact ⟨by decide, hk⟩

theorem fastS1VC_holdsS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    FastS1VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN hB hR
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hos, hstk, hregs, hbfx, stBid', flush', hl1', hl2', hpre, hcomp, hk, hty, hg⟩ := id hinv
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  obtain ⟨hl1'', -⟩ := hl1'
  subst stBid' flush'
  have hs_r : s1.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : s1.regs.lookup "flush" = some (.int .i32 flush, .int .i32) :=
    (hregs "flush" (by decide)).trans hl2
  -- the lookahead at the loop head
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinvS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨look, hlk⟩ : ∃ look, readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "lookahead" = some look := by
    rcases hinvS.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, lkS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q7, _⟩
    exact ⟨lkS, q7⟩
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl hlk
  obtain ⟨r, stk, m, os⟩ := s1
  rw [fastS1_shapeS, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  refine vcExprR_minLookahead_flS ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl look hlk32, u32_262_flS]
  by_cases hz : look < 262
  · rw [cmpOrd_lt_true (by omega)]
    refine vcBranch_one_fb ?_
    have hthen : fastS1ThenS prog gEnv m0 os0 insInv insMeas =
        .block [.expr ((CExpr.var "fill_window").call [CExpr.var "s"]),
          .ifStmt (.logAnd (.binary .lt ((CExpr.var "s").arrow "lookahead") (.paren (.binary .add (.binary .add (.lit 258) (.lit 3)) (.lit 1))))
              (.binary .eq (CExpr.var "flush") (.lit 0)))
            (.block [.returnStmt (some (CExpr.var "need_more"))]) none,
          .ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := rfl
    have hsym_fw : ffw.spec.sym = "fill_window" := ffw.sym_eq
    have hctr : (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "fill_window" =
        some ffw.spec.toCallContract := by
      dsimp only [deflateBlocksSpecEnv]
      rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffp.sym_eq]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ftfb.sym_eq]; decide), ← hsym_fw,
        Zlib.Proof.SpecEnv.insert_self]; rfl
    have hreg_fw : r.lookup "fill_window" = none := by
      have := hregs "fill_window" (by decide); simp only at this; rw [this, hr0]; rfl
    have hstk_fw : stk.lookup "fill_window" = none := by
      have : stk = s0.stack := hstk; rw [this, hs0]; rfl
    rw [hthen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk,
      vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base hreg_fw hstk_fw (by decide) (by decide) h.prog_fnProtos_fill_window ?_
    dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
    refine ⟨hsym_fw, ffw.retTy_eq.symm, by rw [ffw.paramTys_eq], ffw.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m ffw.spec.paramTys ffw.spec.variadic
        [(.ptr dw.stBid 0, huffSPtrTy.decay)] = some [.ptr dw.stBid 0] := by
      rw [ffw.paramTys_eq, ffw.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨_, _, rfl⟩)
    rw [hco]; dsimp only; rw [ffw.pre_eq]
    refine ⟨fillWindowPre_of_pre2 hpre hlk (by omega), ?_⟩
    intro rv m1 os1 hpo
    rw [ffw.post_eq] at hpo
    have hrv : rv = .void := hpo.1.1.1
    have hos1 : os1 = os := hpo.1.1.2.1
    subst hrv; subst os1
    obtain ⟨hstep, hpre1⟩ := fill_step_and_pre2 hpre hpo
    have hgF : dbK3_G fastScratch prog gEnv m0 os0 s0 { regs := r, stack := stk, mem := m1, os := os } dw.stBid := by
      intro e a c
      have hc0 : ∀ sb' soff' dw', dw'.stBid = dw.stBid → DeflateStateInv prog.tags gEnv m (.ptr sb' soff') dw' →
          dbK3_Clause prog.tags m dw'.stBid dw'.headBid := fun sb' soff' dw' hst' hinv' => by
        have := deflateWitness_eq_of_inv hinvS hinv' hst'.symm; subst this
        exact dbK3_clause_of_m11 hinvS (hg e a c)
      have hpre1K := hpre1
      obtain ⟨⟨⟨_, sPtr1, flp1, strmPtr1, sb1, soff1, dw1, _, _, _, _, hargs1, hsp1, hstrmp1, _, _, _, hinv1, _⟩,
        sPL, flL, lvL, hargsL, hlvL, hlvL0, _⟩, _⟩ := hpre1K
      subst hsp1 hstrmp1
      have hst1 : dw1.stBid = dw.stBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs1; exact hargs1.1.symm
      have eL := (List.cons.inj hargsL).1
      subst eL
      have hc1 := a.1 m os dw.stBid m1 os hpo hc0
        (fun lv hl => by have := Option.some.inj (hlvL.symm.trans hl); omega) sb1 soff1 dw1 hst1 hinv1
      have hM1 := dbK3_m11_of_clause hinv1 hc1
      rw [hst1] at hM1
      exact hM1
    have hos0 : os = s0.os := hos
    have hcomp1 := blockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep)
    have hpo' := hpo
    rcases hpo' with ⟨⟨⟨_, _, _, sPf, strmPf, sbf, sofff, dwf, nIf, nIf', aIf, aIf', lkf, lkf', hargsf, hspf,
      hstrmf, hwin, hwin', _, _, _, r_aif, _, r_aif', r_lkf, r_lkf', _, haI_sum, _, _, _, _, _, _, _, _,
      _, _⟩, _⟩, stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, hprog, _⟩
    subst hspf hstrmf
    have ef : dw.stBid = dwf.stBid := by
      have := (List.cons.inj hargsf).1; injection this
    have hstrm_m := hwin.1.2.2.2.2.2.2.2.1
    have hstrm_m1 := hwin'.1.2.2.2.2.2.2.2.1
    rw [← ef] at hstrm_m hstrm_m1 r_lkf r_lkf'
    have e5 : dw.stBid = stB5 := by
      have := (List.cons.inj hargs5).1; injection this
    subst stB5
    have es5 := hstrm5.symm.trans hstrm_m
    simp only [Option.some.injEq, Val.ptr.injEq] at es5
    obtain ⟨es51, es52⟩ := es5
    subst sb5 soff5
    have el5 : look5 = lkf' := Option.some.inj (hlk5.symm.trans r_lkf')
    have ea5 : aI5 = aIf' := Option.some.inj (hai5.symm.trans r_aif')
    have elk : lkf = look := Option.some.inj (r_lkf.symm.trans hlk)
    subst el5 ea5 elk
    have hmeas0 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m, os := os } = lkf + aIf :=
      blockLoopMeas_eq hs_r hlk hstrm_m r_aif
    have hmeas1 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m1, os := os } = n := by
      rw [blockLoopMeas_eq (s := { regs := r, stack := stk, mem := m1, os := os }) hs_r r_lkf' hstrm_m1 r_aif', hk, hmeas0]; omega
    obtain ⟨hlk1_32, hlk1_rf⟩ :=
      readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl r_lkf'
    have hstk0 : stk = [] := hstk.trans hs0
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
    refine vcExprR_minLookahead_flS ?_
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
    refine ⟨trivial, ?_⟩
    rw [u32_rt_bl _ hlk1_32, u32_262_flS]
    -- the `need_more` return
    have hret : flush.toInt = 0 → look5 < 262 → ∀ K' : ContPost, K'.onReturn = K.onReturn →
        vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          K' { regs := r, stack := stk, mem := m1, os := os } (.block [.returnStmt (some (CExpr.var "need_more"))]) := by
      intro hf0 hle K' hK'
      have hreg_nm : r.lookup "need_more" = none := by
        have := hregs "need_more" (by decide); simp only at this; rw [this, hr0]; rfl
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hreg_nm (by rw [hstk0]; rfl) (by decide) enumConst_need_more ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 0) ?_ ?_
      · simp [huffRetTy, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      simp only [hstk0, SymState.exitFn_of_stack_nil]
      rw [hos0, hK']
      exact hR _ _ _ (hcomp _ _ _ (hos0 ▸ block_fill_needMore_post hpre hpo hpre1 r_lkf' (by omega) hf0))
        (fun a c => hgF rfl a c)
    -- the rest: `if (s->lookahead == 0) break;` and the fall-through
    have hrest : ¬ (flush.toInt = 0 ∧ look5 < 262) →
        vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          { normal := fun s' => K.normal (s'.exitBlock r.length stk.length),
            onBreak := fun s' => K.onBreak (s'.exitBlock r.length stk.length),
            onContinue := fun s' => K.onContinue (s'.exitBlock r.length stk.length), onReturn := K.onReturn,
            onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length stk.length) }
          { regs := r, stack := stk, mem := m1, os := os }
          [.ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := by
      intro hnot
      rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
      rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [u32_rt_bl _ hlk1_32, u32_zero_bl]
      by_cases hz1 : look5 = 0
      · rw [cmpOrd_eq_true (by omega)]
        refine vcBranch_one_fb ?_
        rw [vcStmtGen_breakStmt_mk]
        show K.onBreak (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        have hf0 : flush.toInt ≠ 0 := fun hf => hnot ⟨hf, by omega⟩
        exact hB _ rfl rfl ⟨hos, hstk, hregs, dw.stBid, flush, sbf, sofff, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          by rw [r_lkf', hz1], hstrm_m1, by rw [r_aif', hprog.resolve_left (by omega)], hf0, hgF⟩
      · rw [cmpOrd_eq_false (by omega)]
        refine vcBranch_zero_fb ?_
        show K.normal (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          ⟨look5, r_lkf', by omega⟩, hmeas1, ⟨hwOk_of_fill hpo r_lkf' (by omega), fun _ => hwOkExtra_of_fill hpo⟩, hty, hgF⟩
    by_cases hle5 : look5 < 262
    · rw [cmpOrd_lt_true (by omega)]
      refine vcBranch_one_fb ?_
      rw [vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
      rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [i32_rt_bl, i32_zero_bl]
      by_cases hf0 : valIntNum .i32 flush = 0
      · rw [cmpOrd_eq_true hf0]
        exact vcBranch_one_fb (vcBranch_one_fb (hret hf0 hle5 _ rfl))
      · rw [cmpOrd_eq_false hf0]
        exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hf0 hc.1)))
    · rw [cmpOrd_lt_false (by omega)]
      exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hle5 hc.2)))
  · rw [cmpOrd_lt_false (by omega)]
    refine vcBranch_zero_fb ?_
    exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hpre, hcomp, ⟨look, hlk, by omega⟩, hk.symm, ⟨hwOk_of_pre hpre hlk (by omega), fun _ => hwOkExtra_of_pre hpre hlk (by omega)⟩, hty, hg⟩



/-- `deflate_rle` with both finished callees plugged in: remaining are `HdrSmallObl`, the scan annotation
and the narrowed `RleEmitVCS`. -/
noncomputable def deflateRleSpec_closedAll {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hE : RleEmitVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closed5S h userExt (fillWindowSpec2_closed h userExt) (trFlushBlockSpecF_closed0 h userExt)
    scanInv scanMeas hE

/-- `deflate_fast` with the prologue proved: remaining are `HdrSmallObl`, the insert-loop annotation,
the narrowed body rest `FastRestVCS` and the narrowed tail `FastTailVCS`. -/
noncomputable def deflateFastSpec_closedAll {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (h2 : FastRestVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpec_closedS h userExt insInv insMeas
    (fastS1VC_holdsS h userExt _ _ _ _ insInv insMeas) h2 h3

end Zlib.Proof
