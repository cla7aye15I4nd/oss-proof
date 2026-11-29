import Zlib.Proof.DeflateBlocksFrozenBridge
import Zlib.Proof.DeflateBlocksCallees
import Zlib.Proof.DeflateBlocksFastTop2

/-!
# Block functions against the frozen merged pre/post (`Zlib.Proof.DeflateBlocksFrozenTop`)

The chain post `dbA1_FrozenBlockPostO` is now (by `abbrev`) exactly `FrozenDeflateBlockPost`; every exit
proves `DeflateRestSlack`. The local loop precondition `DeflateFastPre2` is equivalent to the frozen
`DeflateFastPre` (`dbA1_fastPre2_of_frozen` / `dbD1_frozen_of_pre2`), so the top specs are restated over
the frozen `DeflateFastPre`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- The local loop precondition implies the frozen one (slack and `last_flush` from `DeflateBlockLoopExtra`). -/
theorem dbD1_frozen_of_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os args) : DeflateFastPre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩,
      sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩, stB3, fl3, hargs3, hx⟩
  subst a2 a3
  have hargs3' := hargs3
  rw [a1] at hargs3'
  have e3 := (List.cons.inj hargs3').1
  injection e3 with e3a
  subst e3a
  have hargs2' := hargs2
  rw [a1] at hargs2'
  have hsp := (List.cons.inj hargs2').1
  have hlvl' : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl := by
    rw [hsp]; exact hlvl
  exact ⟨⟨hlib, _, flush, _, sb, soff, dw, nI, nO, aI, aO, a1, rfl, rfl, a4, a5, a6, a7, a8, a9, a10, a11,
      a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25,
      dbD1_slack_of_extra hx rfl hlvl' hlvl0, hx.1⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩

/-- Retarget a chain spec (pre `DeflateFastPre2`, post = frozen) to the frozen `DeflateFastPre`. -/
noncomputable def dbD1_toFrozenPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {fn : FnDef} (h : InitLibzAllProps prog gEnv m0 os0)
    (f : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbA1_FrozenCallSpec_convert f (fun _ _ _ hp => dbA1_fastPre2_of_frozen hp)
    (fun _ _ _ _ _ _ _ hpo => hpo)
    (fun hslot hp => dbD1_frozen_of_pre2 (deflateFastPre2_mono h hslot (dbA1_fastPre2_of_frozen hp)))
    (fun hslot hp hpo => deflateBlockPost_stack hslot (dbA1_fastPre2_of_frozen hp) hpo)
    (fun hslot hp hpo => deflateBlockPost_drop hslot (dbA1_fastPre2_of_frozen hp) hpo)

/-- `deflate_huff` against the frozen merged types. -/
noncomputable def dbD1_deflateHuffSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbD1_toFrozenPre h (deflateHuffSpec_closedAll h userExt hHdrSmall)

/-- `deflate_rle` against the frozen merged types. -/
noncomputable def dbD1_deflateRleSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbD1_toFrozenPre h (deflateRleSpec_full h userExt hHdrSmall)

/-- `deflate_fast` against the frozen merged types (remaining hypotheses as in `dbTop2_deflateFastSpec`). -/
noncomputable def dbD1_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0) (hBF : dbQ3_LmByteFrame prog gEnv m0 os0)
    (hHW : dbP2_MidHW prog gEnv m0 os0) (hHor : dbC2_MidHorizon prog gEnv m0 os0)
    (hG : dbQ4_InsLoopGlue prog gEnv m0 os0) (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbD1_toFrozenPre h (dbTop2_deflateFastSpec h userExt hHdrSmall hPL hBF hHW hHor hG hM11)

end Zlib.Proof
