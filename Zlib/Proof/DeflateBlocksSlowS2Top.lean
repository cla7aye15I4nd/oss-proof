import Zlib.Proof.DeflateBlocksSlowS2Fl
import Zlib.Proof.DeflateBlocksSlowS2G

/-!
# `deflate_slow` prev-match arm: obligation 1 from the insert loop's exit hash state
(`Zlib.Proof.DeflateBlocksSlowS2Top`)

`dbQ1_PrevFlushObl2` holds as soon as the insert loop's exit predicate `dbH2_LoopExit` carries
`dbS2_LoopHead` (the pinned `dbD4_P` content plus the strict-head / horizon bounds of the `head` entries).
The register clause is `dbH2_LoopExit_regs`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dbS2_prevFlushObl2_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hLH : ∀ s0 s1, dbH2_LoopExit prog s0 s1 → dbS2_LoopHead prog s0 s1) :
    dbQ1_PrevFlushObl2 prog gEnv m0 os0 :=
  dbS2_prevFlushObl2_of (fun _ _ hx => dbH2_LoopExit_regs hx)
    (dbS2_prevFlushObl_of (dbS2_prevMemObl_of hLH (dbS2_prevMem2_holds h)))

end Zlib.Proof
