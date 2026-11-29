import Zlib.Proof.DeflateBlocksSlowPrevLoop5b

/-!
# `deflate_slow`: the pending-match distance from the invariant (`Zlib.Proof.DeflateBlocksSlowK4`)

`dbG4_DistClause` is now stated with the `uInt` distance `dbK4_ud strstart prev_match`
(`(strstart - 1 - prev_match) mod 2^32`, exactly what the C code computes; after a window slide
`match_start -= wsize` may wrap, so the plain-`Nat` form was not an invariant). It follows from
`DeflateStateInv`'s window clause (`match_available = 1 ∧ 3 ≤ match_length →
1 ≤ d ≤ w_size − 262`) via `slowLazyExtra_of_inv`, with `w_size ≤ 2^15`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dbK4_dist_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbG4_DistClause prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx h3
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨sb, soff, dw, _, _, hst, hinv, _⟩ := dbC3_ctx_frame h hctx
  obtain ⟨_, _, _, _, _, _, hlk, hss, hml, hms, _⟩ := hctx
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, _, _, _, r2, _, _, _, b2, b3, _, _, _, _, _, _, _,
    _, _, _, _, _, maS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q4, _⟩
  obtain ⟨_, _, h3c⟩ := slowLazyExtra_of_inv hinv maS ml ms ss look wsize q4 hml hms hss hlk r2
  obtain ⟨_, hd1, hd2⟩ := h3c h3
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) b2
  have hms32 : ms < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hms).1
  have hud : dbK4_ud ss ms = (BitVec.ofNat 32 ss - 1#32 - BitVec.ofNat 32 ms).toNat := rfl
  refine ⟨⟨hms32, by rw [hud]; exact hd1⟩, by rw [hud]; omega⟩

/-- `deflate_slow` against the frozen types, with the pending-match distance discharged. -/
noncomputable def dbK4_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hEntry : dbK2_LoopEntryObl prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateLevelPosPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbK2_deflateSlowSpec h userExt hH hfw hLmEff (dbK4_dist_holds h) hEntry hFl hMa hLv hI2

end Zlib.Proof
