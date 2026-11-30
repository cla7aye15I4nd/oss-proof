import Zlib.Proof.Infback.Modes.Len.Len5

/-!
# `Zlib.Proof.InfbackModesLen6` — the literal arm `[54]`: `LenLitArmVC` and `LenLitW`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- The window after one `*put++ = c; left--;` (one more readable byte). -/
theorem ib_win_after_store {ctx : IbCtx} {m1 m2 : Mem} {wh left : Nat} {put : Val}
    (hwin : IbWin ctx m1 wh left put)
    (hw1 : Writable m1 (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits))
    (hl1 : 1 ≤ left)
    (hmut : MemMutRange m1 m2 ctx.ibw.winBid
      (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left))
      (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left) + 1))
    (hby : ∃ wblk', m2.blocks ctx.ibw.winBid = some wblk' ∧
      ∃ u, wblk'.bytes (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left)) = .byte u) :
    IbWin ctx m2 wh (left - 1)
      (.ptr ctx.ibw.winBid
        (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))).toInt + 1))) := by
  obtain ⟨hwh, hl, hput, hrd⟩ := hwin
  rcases hw1 with ⟨_, _, wblk, hinj, hwb, hwp, hwin_b⟩
  cases hinj
  obtain ⟨wblk', hwb', hmeta, hbytes⟩ := hmut.2.2 wblk hwb
  obtain ⟨wblk'', hwb'', u, hu⟩ := hby
  rw [hwb'] at hwb''; cases hwb''
  have hw2 : Writable m2 (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits) :=
    ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk', rfl, hwb', hmeta.2.2.1.trans hwp,
      by simpa [Mem.inBounds, hmeta.1] using hwin_b⟩
  have hnew : Readable m2 (.ptr ctx.ibw.winBid ctx.ibw.winOff)
      (if wh = 0 then 2 ^ ctx.ibw.wbits - left + 1 else 2 ^ ctx.ibw.wbits) := by
    obtain ⟨b0, off0, blk0, hp0, hb0, hin0, hby0⟩ := hrd
    injection hp0 with e1 e2
    subst e1 e2
    rw [hwb] at hb0; cases hb0
    refine ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk', rfl, hwb', ?_, fun i hi => ?_⟩
    · have h2 : Mem.inBounds wblk' ctx.ibw.winOff (2 ^ ctx.ibw.wbits) = true := by
        simpa [Mem.inBounds, hmeta.1] using hwin_b
      exact inBounds_mono h2 (by split <;> omega)
    · by_cases hio : i = 2 ^ ctx.ibw.wbits - left
      · subst hio; exact ⟨u, hu⟩
      · rw [hbytes _ (by omega)]
        exact hby0 i (by split at hi <;> split <;> omega)
  have hwin1 : IbWin ctx m2 wh left put := ⟨hwh, hl, hput, Readable.mono_len hnew (by split <;> omega)⟩
  exact IbWin.advance hwin1 hw2 hl1 hnew

end Zlib.Proof.Infback
