import Zlib.Proof.Deflate.Api.Set.Dict13

/-!
# `deflateSetDictionary`: the insert-step data preservation (`Zlib.Proof.DeflateApiSetDict14`)

`sdLIns_pre_next`: the premises of one insert step (`SDLInsPreW`) at `str` together with the step's write facts
(`SDLInsPostW`) give the premises at `str + 1` (with the new `ins_h`, the written `prev` / `head` blocks),
provided the window byte at `str + 3` is initialised and in bounds; `sdLIns_frame`: every other block is unchanged.
These discharge the pointer / layout part of `SDLQStep`; what remains of it is the relaxed deflate invariant.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem sdLIns_frame {prog : Prog} {dw : DeflateWitness} {mI : Mem} {os : OSState} {str : Nat}
    {vals : FieldVals} {hm wk : Nat} {pblk hblk : Block}
    {H : BitVec 32} {mA : Mem} {hv : BitVec 16} {m1 : Mem} {pblk1 : Block} {m2 : Mem} {hblk2 : Block}
    (hpost : SDLInsPostW prog dw mI os str vals hm wk pblk hblk H mA hv m1 pblk1 m2 hblk2)
    (b : BlockId) (hb : (mI.blocks b).isSome = true)
    (h1 : b ≠ dw.stBid) (h2 : b ≠ dw.prevBid) (h3 : b ≠ dw.headBid) :
    m2.blocks b = mI.blocks b := by
  obtain ⟨_, shbA, _, _, _, _, _, hmut1, _, _, _, _, hmut2, _, _⟩ := hpost
  rw [hmut2.2.1 _ h3, hmut1.2.1 _ h2]
  exact shbA.sh.eff_block.2.2.1 b hb (touchesBlock_nil _) h1 id

theorem sdLIns_pre_next {prog : Prog} {dw : DeflateWitness} {mI : Mem} {os : OSState} {str : Nat}
    {vals : FieldVals} {ih : BitVec 32} {hsh hm wk hsz : Nat} {wblk pblk hblk : Block}
    {H : BitVec 32} {mA : Mem} {hv : BitVec 16} {m1 : Mem} {pblk1 : Block} {m2 : Mem} {hblk2 : Block}
    (hpre : SDLInsPreW prog dw mI str vals ih hsh hm wk hsz wblk pblk hblk)
    (hpost : SDLInsPostW prog dw mI os str vals hm wk pblk hblk H mA hv m1 pblk1 m2 hblk2)
    (hw1 : dw.winBid ≠ dw.stBid) (hw2 : dw.winBid ≠ dw.prevBid) (hw3 : dw.winBid ≠ dw.headBid)
    (hn1 : str + 3 < wblk.size) (hn2 : ∃ u : UInt8, wblk.bytes (str + 3) = .byte u) (hn3 : str + 3 < 65536) :
    SDLInsPreW prog dw m2 (str + 1) (vals.set "ins_h" (.int .u32 H)) H hsh hm wk hsz wblk pblk1 hblk2 := by
  obtain ⟨_, _, hsh_, hhm, hwin, hpv, hhd, hwm, hwk, hsh16, hm32, hhm', _, hwb, _, _, hpb, hpp, hpsz, hpev,
    hhb, hhp, hhsz, hhev, hrd, hsp, hsh', hph⟩ := hpre
  obtain ⟨_, shbA, _, hAhd, _, hb1, hwa1, hmut1, _, _, hb2, hwa2, hmut2, hrd2, hoth2⟩ := hpost
  have hst2 : m2.blocks dw.stBid = mA.blocks dw.stBid := (hmut2.2.1 _ hsh').trans (hmut1.2.1 _ hsp)
  have hwin2 : m2.blocks dw.winBid = some wblk := by
    rw [hmut2.2.1 _ hw3, hmut1.2.1 _ hw2]
    exact (shbA.sh.eff_block.2.2.1 dw.winBid (by simp [hwb]) (touchesBlock_nil _) hw1 id).trans hwb
  refine ⟨shbA.sh.sAt.of_blocks_eq hst2, FieldVals.set_self _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, hwk, hsh16, hm32, hhm',
    by omega, hwin2, by omega, by rw [show str + 1 + 2 = str + 3 by omega]; exact hn2,
    (hmut2.2.1 _ hph).trans hb1, hwa1.1.2.2.1.trans hpp, by rw [hwa1.1.1]; exact hpsz,
    by rw [hwa1.1.2.2.2.2]; exact hpev, hb2, hwa2.1.2.2.1.trans hhp, by rw [hwa2.1.1]; exact hhsz,
    by rw [hwa2.1.2.2.2.2]; exact hhev, fun i hi => ?_, hsp, hsh', hph⟩
  · rw [FieldVals.set_ne _ _ (by decide)]; exact hsh_
  · rw [FieldVals.set_ne _ _ (by decide)]; exact hhm
  · rw [FieldVals.set_ne _ _ (by decide)]; exact hwin
  · rw [FieldVals.set_ne _ _ (by decide)]; exact hpv
  · rw [FieldVals.set_ne _ _ (by decide)]; exact hhd
  · rw [FieldVals.set_ne _ _ (by decide)]; exact hwm
  · by_cases hiH : i = H.toNat
    · subst hiH; exact ⟨_, hrd2⟩
    · rw [hoth2 i hiH (by omega), readVal_eq_of_blocks_eq prog.tags (hmut1.2.1 _ (Ne.symm hph)),
        readVal_eq_of_blocks_eq prog.tags hAhd]
      exact hrd i hi

/-- `deflateSetDictionary_safe` with the outer measure fixed to `sdM1` (`SDLAFill` from `SDLAFillP` and
`SDLAPin`, `sdLAFill_of`). -/
theorem deflateSetDictionary_safe_of_loopHyps' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (P : SymState → Mem → Prop) (Q : SymState → Nat → Nat → Mem → Prop) (X : SDExitX)
    (hinit : SDLInit prog gEnv m0 os0 P) (hrd : SDLRead prog gEnv m0 os0 P) (hss : SDLReadSS prog gEnv m0 os0 P)
    (hexit : SDLExit prog gEnv m0 os0 P X)
    (hqi : SDLQInit prog gEnv m0 os0 P Q) (hqp : SDLQPre prog gEnv m0 os0 P Q) (hqs : SDLQStep prog gEnv m0 os0 P Q)
    (hview : SDLAView prog gEnv m0 os0 P Q) (hfillP : SDLAFillP prog gEnv m0 os0 P Q)
    (hpin : SDLAPin prog gEnv m0 os0 P Q) (hpost : SDTailPost prog gEnv m0 os0 X) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_loopHyps h P (sdM1 prog.tags) Q X hinit hrd hss hexit hqi hqp hqs hview
    (sdLAFill_of P Q hfillP hpin) hpost

end Zlib.Proof.DeflateApi
