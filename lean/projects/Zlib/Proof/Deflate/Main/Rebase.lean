import Zlib.Proof.Deflate.Main.Pending
import Zlib.Proof.Deflate.Main.Lift
import Zlib.Proof.Deflate.Main.RankErr

/-!
# `deflate()` — re-basing the continuation onto the post-`last_flush` memory (`Zlib.Proof.DeflateMainRebase`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dm3Tail'_of_rebase {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DM3Tail3 h userExt B) : DM3Tail' h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  subst hdw
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, hfr, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv hinv0; subst hdw0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw.stBid hstO
  have hstc : mc.blocks dw.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw.stBid hstO).2
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hS : m3.blocks sb = m.blocks sb := (hmut.2.1 sb hsbne).trans (hmu.2 sb)
  have hTF : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; simp
  refine vcStmtListGen_mono ?_
    (ht m mc m3 os sb soff flush dw.stBid lf hpre0 hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw rfl hinv hinv3)
  refine ⟨fun s hs => ?_, fun _ hs => hs, fun _ hs => hs, fun v m' os' hs => ?_, fun _ _ hs => hs⟩
  · exact ⟨⟨frozenDeflatePost_lift_lf h hpre0 hmu hmut hinv hinv3 hrd hs.1.1,
      dmXC_lift_lf f1 hinv hinv3 hS hTF hlf3 hlf hs.1.2⟩, dmXEC_lift hinv hinv3 hTF hs.2.1,
      fun he => hs.2.2 (he.congr ((hmut.2.1 _ (Ne.symm hne)).trans (hmu.2 _)))⟩
  · exact ⟨⟨frozenDeflatePost_lift_lf h hpre0 hmu hmut hinv hinv3 hrd hs.1.1,
      dmXC_lift_lf f1 hinv hinv3 hS hTF hlf3 hlf hs.1.2⟩, dmXEC_lift hinv hinv3 hTF hs.2.1,
      fun he => hs.2.2 (he.congr ((hmut.2.1 _ (Ne.symm hne)).trans (hmu.2 _)))⟩

end Zlib.Proof
