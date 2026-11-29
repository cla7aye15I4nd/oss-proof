import Zlib.Proof.DeflateBlocksHuffS1

/-!
# `deflate_huff` loop body after the prologue: emission and `if (bflush) FLUSH_BLOCK(s, 0)`
(`Zlib.Proof.DeflateBlocksHuffRest`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def huffEmitList (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match huffRest2 prog gEnv m0 os0 with
  | [a, b, c, _] => [huffS2 prog gEnv m0 os0, a, b, c]
  | _ => []

def huffS6 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match huffRest2 prog gEnv m0 os0 with
  | [_, _, _, d] => d
  | _ => .nop

def huffS6Then (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match huffS6 prog gEnv m0 os0 with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem huffRest_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    huffS2 prog gEnv m0 os0 :: huffRest2 prog gEnv m0 os0 =
      huffEmitList prog gEnv m0 os0 ++ [huffS6 prog gEnv m0 os0] := rfl

theorem huffS6_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    huffS6 prog gEnv m0 os0 = .ifStmt (.var "bflush") (huffS6Then prog gEnv m0 os0) none := rfl

/-- State after `match_length = 0; _tr_tally_lit(...); lookahead--; strstart++;`. -/
def HuffEmitted (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ≠ "bflush" → s2.regs.lookup x = s0.regs.lookup x) ∧
  ∃ stBid flush bfv,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    s2.regs.lookup "bflush" = some (.int .i32 bfv, .int .i32) ∧
    DeflateFastPre prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s2.mem ∧
    blockLoopMeas prog.tags s2 < n ∧
    (bfv.toInt = 0 → DeflateFastPre2 prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush]) ∧
    (bfv.toInt ≠ 0 →
      (∃ sn, readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "sym_next" = some sn ∧ 0 < sn) ∧
      ∃ lf, readIntField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2)

/-- Narrowed obligation 1b-i: the emission statements. -/
def HuffEmitVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    HuffMid prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffEmitted prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (huffEmitList prog gEnv m0 os0)

/-- Narrowed obligation 1b-ii: the `FLUSH_BLOCK(s, 0)` block when `bflush != 0`. -/
def HuffFlushBlockVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (n : Nat) (stBid : BlockId) (flush bfv : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    HuffEmitted prog gEnv m0 os0 s0 n s2 →
    s2.regs.lookup "bflush" = some (.int .i32 bfv, .int .i32) → bfv.toInt ≠ 0 →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      blockLoopMeas prog.tags s3 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s3) s3 → K.normal s3) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (huffS6Then prog gEnv m0 os0)

theorem huffRestVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    (hE : HuffEmitVC prog gEnv m0 os0 userExt ffw ftfb ffp flm)
    (hF : HuffFlushBlockVC prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    HuffRestVC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid hN hR
  rw [huffRest_shape]
  refine vcStmtListGen_append (J := fun s2 => s2.regs.length = s1.regs.length ∧
      s2.stack.length = s1.stack.length ∧ HuffEmitted prog gEnv m0 os0 s0 n s2)
    (fun _ => rfl) (fun _ => rfl) (hE _ s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid
      (fun s2 hl hs he => ⟨hl, hs, he⟩)) ?_
  rintro s2 ⟨hl, hs, he⟩
  obtain ⟨r, stk, m, os⟩ := s2
  rw [vcStmtListGen_singleton_mk, huffS6_shape, vcStmtGen_ifStmt_none_mk]
  obtain ⟨hos, hstk, hregs, stBid', flush', bfv, hl1', hl2', hbf, hpre, hcomp, hmeas, hz, hnz⟩ := id he
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  rw [vcExprR_var_mk, hbf, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  have key : bfv.toInt = 0 ↔ bfv = 0 := by
    constructor
    · intro h0; apply BitVec.eq_of_toInt_eq; simpa using h0
    · rintro rfl; rfl
  refine ⟨fun hne => hF K s0 _ n stBid flush bfv hl1 hl2 hr0 hs0 he hbf (fun h0 => hne (key.mp h0))
      (fun s3 h1 h2 hm hi => hN s3 (h1.trans hl) (h2.trans hs) hm hi) hR, fun hz0 => ?_⟩
  have hb0 : bfv = 0 := by simpa using hz0
  exact hN _ hl hs hmeas ⟨hos, hstk, hregs, ⟨_, hbf⟩, stBid, flush, hl1, hl2, hz (key.mpr hb0), hcomp, rfl⟩

end Zlib.Proof

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate_huff` as a `FrozenCallSpec` (corrected precondition `DeflateFastPre2`, frozen post),
from `h`, `userExt`, the two unfinished callee specs, and the three remaining narrowed body
obligations; the function entry, loop introduction/invariant, the whole `fill_window` prologue
(including both of its exits) and the `bflush == 0` path are proved. -/
noncomputable def deflateHuffSpec_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (hE : HuffEmitVC prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hF : HuffFlushBlockVC prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hT : HuffTailVC prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateHuffSpec_fp h userExt ffw ftfb
    (deflateHuffVC_of h userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (huffBodyVC_of (huffS1VC_holds h userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
        (huffRestVC_of hE hF)) hT)

end Zlib.Proof
