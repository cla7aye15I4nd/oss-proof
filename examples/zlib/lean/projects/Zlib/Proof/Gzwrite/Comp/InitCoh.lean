import Zlib.Proof.Gzwrite.Comp.PostC2W
import Zlib.Proof.Gzwrite.Init.Coh

/-! # Toward `GzwCompInitCohHyp` (item 3, started) (`Zlib.Proof.GzwriteCompInitCoh`)

On the first call (`size = 0`) the relaxed `gz_comp` pre-state is a full write-step pre-state (the input clause
is vacuous without buffers), so the coherent `gz_init` post (`FrozenGzInitPostC`) yields a frozen step from the
caller's own witness. Remaining for `GzwCompInitCohHyp`: switch the `gz_comp` chain's `gz_init` contract to
`FrozenGzInitPostC`, record that step in `GzwCompLoopEntry` / the direct-mode invariant, and compose it with each
exit's step (`gzw_frozenStepPost_trans`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_inv_upgrade_size0 {tP cX : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX false tags gEnv m gw)
    (h0 : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0) :
    GzStateInvBase tP cX true tags gEnv m gw := by
  obtain ⟨hnd, hgz, hpath, hmsg, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := hinv
  rw [h0] at f3; cases f3
  exact ⟨hnd, hgz, hpath, hmsg, mode, fd, 0, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, h0, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, fun h => absurd h.1 (Nat.lt_irrefl 0)⟩

theorem gzw_pre_upgrade_size0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} (hp : GzWriteStepPreCore false prog gEnv m0 os0 m os gw)
    (h0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0) :
    GzWriteStepPre prog gEnv m0 os0 m os gw :=
  ⟨hp.1, gzw_inv_upgrade_size0 hp.2.1 h0, hp.2.2⟩

/-- The `gz_init` step of the first call, from the coherent `gz_init` post. -/
theorem gzw_comp_initStep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {flush : BitVec 32} {rv : Val} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (h0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (hpo : FrozenGzInitPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1) :
    ∃ gwP gw1, gwP.gzBid = gw.gzBid ∧ GzWriteStepPreCore false prog gEnv m0 os0 m os gwP ∧
      FrozenGzWriteStepPost prog gEnv m0 os0 m os gwP m1 os1 gw1 := by
  obtain ⟨gwP, flP, hargsP, hpP, _⟩ := hpre
  have hgP : gwP.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.1.symm
  obtain ⟨gw1, F⟩ := hpo.2.1 gwP (by rw [hgP]) (gzw_pre_upgrade_size0 hpP (by rw [hgP]; exact h0))
  exact ⟨gwP, gw1, hgP, hpP, F⟩

end Zlib.Proof
