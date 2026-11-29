import Zlib.Proof.DeflateBlocksFastTail
import Zlib.Proof.DeflateBlocksFastHead
import Zlib.Proof.DeflateBlocksP1Top
import Zlib.Proof.DeflateBlocksSlowQ1Top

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

/-- `deflate_fast` against exactly the frozen `DeflateFastPre` / `FrozenDeflateBlockPost`. -/
noncomputable def dbTF_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbP1x_dropEntry (fun _ _ _ hp => hp.1)
    (dbP1x_deflateFastSpec h userExt longestMatch_byteEffect dbTF_fastBreakM11)

/-- `deflate_huff` against exactly the frozen `DeflateFastPre` / `FrozenDeflateBlockPost`. -/
noncomputable def dbTF_deflateHuffSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbP1x_dropEntry (fun _ _ _ hp => hp.1) (dbP1x_deflateHuffSpec h userExt)

/-- `deflate_rle` against exactly the frozen `DeflateFastPre` / `FrozenDeflateBlockPost`. -/
noncomputable def dbTF_deflateRleSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbP1x_dropEntry (fun _ _ _ hp => hp.1) (dbP1x_deflateRleSpec h userExt)

/-- `deflate_slow` against exactly the frozen `DeflateSlowPre` / `FrozenDeflateBlockPost`; open `hFlO`
(prev-arm re-entry at its exit memory), `hMaC` (lazy-literal arm after the tally, including the C9 callee
obligation). -/
noncomputable def dbTF_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hFlO : dbQ1_PrevFlushObl2 prog gEnv m0 os0)
    (hMaC : dbQ1_MaContObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbP1x_dropEntry (fun _ _ _ hp => hp.1.1)
    (dbP1x_deflateSlowSpec h userExt longestMatch_byteEffect dbQ1_slowHorizon_holds
      (dbQ1_prevFlush_of h userExt _ _ _ _ (dbQ1_prevFlushObl_of h hFlO))
      (dbQ1_maArm_of h userExt _ _ _ _ (dbQ1_maFacts_holds h) hMaC) dbTF_slowLevel_holds)

end Zlib.Proof.DeflateBlocks
