import Zlib.Proof.Deflate.Blocks.N1Top
import Zlib.Proof.Deflate.Blocks.Slow.Q1
import Zlib.Proof.Deflate.Blocks.Slow.Q1Ma
import Zlib.Proof.Deflate.Blocks.Slow.Q1Fl

/-!
# `deflate_slow` over the frozen `DeflateSlowPre`, horizon discharged (`Zlib.Proof.DeflateBlocksSlowQ1Top`)

`dbN1_deflateSlowSpecS` with `hHor` (`dbM2_SlowHorizon`) discharged by `dbQ1_slowHorizon_holds`
(the horizon is carried in `SlowMidS`), and `hMa` narrowed to `dbQ1_MaContObl` (`DeflateBlocksSlowQ1Ma`).
`hFl` narrowed to `dbQ1_PrevFlushObl2` (`DeflateBlocksSlowQ1Fl`; the `FLUSH_BLOCK` callee obligations
discharged by `flushBlockObl_of_fastPre`).
`hLv` discharged by `dbTF_slowLevel_holds`. Remaining: `hLmEff` (M18), `hFlO`, `hMaC`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

noncomputable def dbQ1_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hFlO : dbQ1_PrevFlushObl2 prog gEnv m0 os0)
    (hMaC : dbQ1_MaContObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (fun m os args => DeflateSlowPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (dbN1_BlockPostN prog gEnv m0 os0) :=
  dbN1_deflateSlowSpecS h userExt hLmEff dbQ1_slowHorizon_holds (dbQ1_prevFlush_of h userExt _ _ _ _ (dbQ1_prevFlushObl_of h hFlO))
    (dbQ1_maArm_of h userExt _ _ _ _ (dbQ1_maFacts_holds h) hMaC) dbTF_slowLevel_holds

end Zlib.Proof
