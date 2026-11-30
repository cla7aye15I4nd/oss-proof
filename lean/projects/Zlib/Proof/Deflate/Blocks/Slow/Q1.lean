import Zlib.Proof.Deflate.Blocks.Slow.M2Entry

/-!
# `deflate_slow`: the horizon `dbM2_SlowHorizon` discharged (`Zlib.Proof.DeflateBlocksSlowQ1`)

`SlowMidS` now carries `dbN3_Hor` (`strstart + MIN_LOOKAHEAD ≤ window_size`) in its lookahead clause,
produced by the prologue (`slowS1VC_of`, `dbP5_slowS1VC_ofT`): after `fill_window` from its post (`hwOkExtra_of_fill`),
otherwise from `lookahead ≥ MIN_LOOKAHEAD` and the window clause of the invariant (`dbN3_hor_of_pre2`).
The arms context reads `strstart` at the same memory, so the horizon is immediate.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dbQ1_slowHorizon_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    dbM2_SlowHorizon prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx ws hws
  obtain ⟨hl1, _, _, _, _, hmid, _, hssC, _⟩ := hctx
  obtain ⟨_, _, _, _, stBid', flush', hl1', _, _, _, ⟨_, _, _, hH⟩, _⟩ := hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  exact hH ss ws hssC hws

end Zlib.Proof
