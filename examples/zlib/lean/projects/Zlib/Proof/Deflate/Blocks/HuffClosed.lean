import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.HuffEmitVC
import Zlib.Proof.Deflate.Blocks.FlushVC

/-!
# `deflate_huff`: `if (bflush) FLUSH_BLOCK(s, 0);` and the closed spec (`Zlib.Proof.DeflateBlocksHuffClosed`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem huffS6Then_eq (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    huffS6Then prog gEnv m0 os0 = flushBlockAnn 0 := rfl

/-- Narrowed semantic obligation for the in-loop `FLUSH_BLOCK(s, 0)`: from a post-emission state with
`bflush != 0`, the `FLUSH_BLOCK` obligations `FlushBlockObl` hold for the loop continuation. -/
def HuffFlushGlue (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush bfv : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    HuffEmitted prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    r.lookup "bflush" = some (.int .i32 bfv, .int .i32) → bfv.toInt ≠ 0 →
    (∀ s3, s3.regs.length = r.length → s3.stack.length = 0 →
      blockLoopMeas prog.tags s3 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s3) s3 → K.normal s3) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    FlushBlockObl prog gEnv m0 os0 K r m os stBid 0

theorem huffFlushBlockVC_of_glue {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hG : HuffFlushGlue prog gEnv m0 os0) :
    HuffFlushBlockVC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 s2 n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hem.2.1.trans hs0
  subst hstk
  rw [huffS6Then_eq]
  exact flushBlock_vc h (hG K s0 r m os n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR)

/-- `deflate_huff` as a `FrozenCallSpec` from `h`, `userExt`, the two unfinished callee specs, the
narrowed `FLUSH_BLOCK` glue and the narrowed tail VC; the emission path is proved
(`huffEmitVC_holds`) and the in-loop `FLUSH_BLOCK` VC traversal is proved (`flushBlock_vc`). -/
noncomputable def deflateHuffSpec_closed2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (hG : HuffFlushGlue prog gEnv m0 os0)
    (hT : HuffTailVC prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateHuffSpec_closed h userExt ffw ftfb
    (huffEmitVC_holds h userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt))
    (huffFlushBlockVC_of_glue h userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) hG) hT

end Zlib.Proof
