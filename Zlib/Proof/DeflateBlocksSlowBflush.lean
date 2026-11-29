import Zlib.Proof.DeflateBlocksSlowElseMem

/-! # `deflate_slow`: `SlowBreakBflush` (M15) discharged (`Zlib.Proof.DeflateBlocksSlowBflush`)

`SlowBreakStateS` now records the `bflush` register type (last conjunct), supplied by the prologue's
only `break` site from the loop invariant. -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dbG5_slowBreakBflush {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    SlowBreakBflush prog gEnv m0 os0 := by
  intro _ _ hb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv⟩ := hb
  exact hv

/-- `deflate_slow` meets its frozen spec; `SlowBreakBflush` (M15) discharged. -/
noncomputable def dbG5_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hF : dbG3_ElseFacts prog gEnv m0 os0)
    (hA2 : dbA2_SlowNarrow prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbN1_LevelPosPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbG3_deflateSlowSpec h userExt insInv insMeas hH hfw hLmEff hPrev hMa hF dbG5_slowBreakBflush hA2

end Zlib.Proof
