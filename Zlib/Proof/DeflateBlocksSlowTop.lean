import Zlib.Proof.DeflateBlocksSlowS1
import Zlib.Proof.DeflateBlocksSlowTail

/-! # `deflate_slow`: current top-level theorem (`Zlib.Proof.DeflateBlocksSlowTop`) -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate_slow` with prologue, `INSERT_STRING`, the `prev_*` save and the no-pending tail proved;
remaining: M11 at entry and through `fill_window`, the `longest_match` block + three arms, and the
pending-literal tail. -/
noncomputable def deflateSlowSpec_closedS6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hA : SlowArmsVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (hP : SlowPendingLitVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateSlowSpec_closedS4 h userExt hHdrSmall insInv insMeas hH hfw hA (slowTailVC_of h userExt _ _ _ _ hP)

end Zlib.Proof
