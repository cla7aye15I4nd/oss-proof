import Zlib.Proof.DeflateBlocksFastTail
import Zlib.Proof.DeflateBlocksFastHead

/-!
# Block functions: final discharges (`Zlib.Proof.DeflateBlocksTopFinal`)

`FastBreakM11` (the M11 head clause at `deflate_fast`'s `break` state) follows from the invariant's
`DeflateHeadHorizon` (Phase 1) and `0 < level`, which `DeflateFastPre2` carries at the break state.
-/

namespace Zlib.Proof.DeflateBlocks

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dbTF_fastBreakM11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    FastBreakM11 prog gEnv m0 os0 := by
  intro s0 s2 hB stBid hs sb soff dw hst hinv
  obtain ⟨_, _, _, stBid', flush, _, _, hs', _, hpre, _⟩ := hB
  rw [hs] at hs'
  have e : stBid = stBid' := by
    have := Option.some.inj hs'
    injection this with h1; injection h1
  subst e
  obtain ⟨sPtr, fl, lvl, hargs, hlvl, hpos, _⟩ := hpre.1.2
  have esp : sPtr = .ptr stBid 0 := by
    have := (List.cons.inj hargs).1; exact this.symm
  subst esp
  rw [← hst] at hlvl
  exact dbA2_fhb_of_inv hinv hlvl (by omega)

end Zlib.Proof.DeflateBlocks
