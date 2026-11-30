import Zlib.Proof.Deflate.Blocks.Spec
import Zlib.Proof.Trees.Flush.Block.Lazy
import Zlib.Proof.Deflate.FlushPendingLazy

/-! # The relaxed callee contracts of the block functions (`Zlib.Proof.DeflateBlocksLazyEnv`)

Kept out of `DeflateBlocksSpec` so that the `deflate()` chain (which imports `DeflateBlocksStep`) does not
see the Lazy proof modules. -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- The relaxed `_tr_flush_block` contract used by the block functions. -/
noncomputable abbrev dbL_tfb {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : TrFlushBlockSpecF prog gEnv m0 os0 userExt :=
  Zlib.Proof.TreesFlushBlockLazy.trFlushBlockSpecLazy h userExt

/-- The relaxed `flush_pending` contract used by the block functions. -/
noncomputable abbrev dbL_fp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : FlushPendingSpec2 prog gEnv m0 os0 userExt :=
  flushPendingSpecLazy h userExt

end Zlib.Proof
