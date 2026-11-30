import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Rle.Tail

/-!
# `deflate_rle` loop body split (`Zlib.Proof.DeflateBlocksRleBody`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def rleS1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleForBody prog gEnv m0 os0 scanInv scanMeas with
  | .block (s :: _) => s
  | _ => .nop

def rleS2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleForBody prog gEnv m0 os0 scanInv scanMeas with
  | .block (_ :: s :: _) => s
  | _ => .nop

def rleRest2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : List AnnStmt :=
  match rleForBody prog gEnv m0 os0 scanInv scanMeas with
  | .block (_ :: _ :: t) => t
  | _ => []

theorem rleForBody_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleForBody prog gEnv m0 os0 scanInv scanMeas =
      .block (rleS1 prog gEnv m0 os0 scanInv scanMeas :: rleS2 prog gEnv m0 os0 scanInv scanMeas ::
        rleRest2 prog gEnv m0 os0 scanInv scanMeas) := rfl

/-- Narrowed obligation 1a: the prologue `if (s->lookahead <= MAX_MATCH) { fill_window(s); ... }`. -/
def RleS1VC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0 stBid flush → s0.stack = [] →
    blockLoopInv prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffMid prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffBreakState prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (rleS1 prog gEnv m0 os0 scanInv scanMeas)

/-- Narrowed obligation 1b: `match_length = 0`, the run-length scan, the match / literal arms,
`if (bflush) FLUSH_BLOCK(s, 0)`, from a `HuffMid` state. -/
def RleRestVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0 stBid flush → s0.stack = [] →
    HuffMid prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      blockLoopMeas prog.tags s2 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (rleS2 prog gEnv m0 os0 scanInv scanMeas :: rleRest2 prog gEnv m0 os0 scanInv scanMeas)

theorem rleBodyVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {scanInv : SymState → Nat → SymState → Prop} {scanMeas : SymState → Nat}
    (h1 : RleS1VC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas)
    (h2 : RleRestVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas) :
    RleBodyVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN _ hB hR
  obtain ⟨r, stk, m, os⟩ := s1
  rw [rleForBody_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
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

/-- `deflate_rle` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs, the scan annotation and
the two narrowed body obligations (prologue `RleS1VC`, rest `RleRestVC`). -/
noncomputable def deflateRleSpec_closed3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (h1 : RleS1VC prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas)
    (h2 : RleRestVC prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closed2 h userExt ffw ftfb scanInv scanMeas (rleBodyVC_of h1 h2)

end Zlib.Proof
