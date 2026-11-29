import Zlib.Proof.DeflateBlocksFrozenTop
import Zlib.Proof.DeflateBlocksM18

/-!
# `deflate_fast`: M19 discharged (`Zlib.Proof.DeflateBlocksE1`)

`HWOk` (inside `HuffMidS`) now also carries `2 ≤ lookahead → strstart + 260 ≤ high_water` and
`strstart + 262 ≤ window_size` (established after `fill_window` from the strong post's
`str1 + 263 ≤ window_size` / `min window_size (str1 + look' + 258) ≤ high_water`, and without a fill
from `262 ≤ lookahead` and `strstart + lookahead ≤ window_size ≤ ...`), so P2's `dbP2_MidHW` and C2's
`dbC2_MidHorizon` hold outright.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dbE1_midHW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : dbP2_MidHW prog gEnv m0 os0 := by
  intro s0 n r m os stBid hl1 hmid
  obtain ⟨_, _, _, _, stBid', flush', hl1', _, _, _, _, _, hhw, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  obtain ⟨ss, hw, rss, rhw, h260, _⟩ := hhw.2 rfl
  intro ss' look hw' hss hlk hhw' h2
  have e1 := Option.some.inj (rss.symm.trans hss)
  have e2 := Option.some.inj (rhw.symm.trans hhw')
  subst e1 e2
  exact h260 look hlk h2

theorem dbE1_midHor {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : dbC2_MidHorizon prog gEnv m0 os0 := by
  intro s0 n r m os stBid hl1 hmid
  obtain ⟨_, _, _, _, stBid', flush', hl1', _, _, _, _, _, hhw, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  obtain ⟨ss, hw, rss, rhw, _, h262⟩ := hhw.2 rfl
  intro ss' ws hss hws
  have e1 := Option.some.inj (rss.symm.trans hss)
  subst e1
  exact h262 ws hws

/-- (M18) The byte-level frame of `longest_match` is not derivable from `FrozenLongestMatchPost`
(see `DeflateBlocksM18`); it is restated as the callee-post clause `dbM18_LmByteEffect` proposed for the
next spec pass (`longest_match` changes only bytes `176..180` (`match_start`) of the state block). -/
theorem dbE1_lmByteFrame {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hC : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0) : dbQ3_LmByteFrame prog gEnv m0 os0 :=
  DeflateBlocks.dbM18_byteFrame_of_clause hC

/-- `deflate_fast` against the frozen types; `hHW` / `hHor` (M19) discharged, `hBF` (M18) restated as the
callee clause `hLmEff`. -/
noncomputable def dbE1_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hG : dbQ4_InsLoopGlue prog gEnv m0 os0) (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbD1_deflateFastSpec h userExt hHdrSmall hPL (dbE1_lmByteFrame hLmEff) dbE1_midHW dbE1_midHor hG hM11

end Zlib.Proof
