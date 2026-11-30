import Zlib.Proof.Gzread.Fetch.Gzip2

/-! # `gz_fetch`, `GZIP` arm: the step after `gz_decomp` (`GzrDecompStepUp`) (`Zlib.Proof.GzreadFetchUp`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Upgrading `checkReadX` from the `x.have` / `x.next` facts. -/
theorem gzr_inv_upX {tP cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {ob : BlockId}
    {sz xh : Nat} (h : GzStateInvBase tP false cI tags gEnv m gw) (hout : gw.out? = some ob)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hhv : readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xh) (hle : xh ≤ 2 * sz)
    (hnx : readField? tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0))
    (hrd : xh = 0 ∨ Readable m (.ptr ob 0) xh) :
    GzStateInvBase tP true cI tags gEnv m gw := by
  rcases h with ⟨a1, a2, a3, a4, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [hszF] at f3; cases f3
  rw [hhv] at f12; cases f12
  refine ⟨a1, a2, a3, a4, mode, fd, sz, want, direct, again, past, level, strategy, skip, err, xh, xPos,
    f1, f2, hszF, f4, f5, f6, f7, f8, f9, f10, f11, hhv, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, fun hc => ?_, hwrite⟩
  obtain ⟨hdr, inBid, outBid, iw0, inBlk, outBlk, hin, hout', hst0, hib, hik, hip, hisz, hial, hinf,
    hob, hok, hop, hosz, hoal, houf, hisi, hacc, hhead, hsm, hni, _⟩ := hread hc
  rw [hout] at hout'; cases hout'
  refine ⟨hdr, inBid, ob, iw0, inBlk, outBlk, hin, hout, hst0, hib, hik, hip, hisz, hial, hinf,
    hob, hok, hop, hosz, hoal, houf, hisi, hacc, hhead, hsm, hni, fun _ => ⟨hle, ?_⟩⟩
  rcases hrd with h0 | ⟨b, off, blk, e, hb, _, hby⟩
  · exact Or.inl h0
  · injection e with e1 e2
    subst e1; subst e2
    rw [hob] at hb; cases hb
    refine Or.inr ⟨0, hnx, by omega, fun j hj => ?_⟩
    obtain ⟨u, hu⟩ := hby j hj
    exact ⟨u, by simpa using hu⟩

theorem gzr_decompStepUp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : GzrDecompStepUp prog gEnv m0 os0 := by
  intro m1 os1 gw1 r gw2 m2 os2 ob sz S1 hout hszF hno hao W F
  obtain ⟨no, ao, xh, ao', _, hno5, hao5, hhv5, _, hle5, hxh5, hnx5, hrd5, _, _, _, hout5, _, hsz5, _⟩ := W
  rw [hno] at hno5; cases hno5
  have hxle : xh ≤ 2 * sz := by have := hao ao hao5; omega
  obtain ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := F
  have hout2 : gw2.out? = some ob := hout5.trans hout
  have hinv' := gzr_inv_upX hinv hout2 (hsz5.trans hszF) hhv5 hxle hnx5 hrd5
  have P : FrozenGzReadStepPostCore true prog gEnv m0 os0 m1 os1 gw1 (fun b => PtrBlock (.ptr ob 0) = some b)
      m2 os2 gw2 :=
    ⟨⟨hlib, herr, hbid', hpid, hinv', hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff, hmod⟩
  have hobO : ob ∈ gw1.ownedList := by simp [GzWitness.ownedList, hout]
  have P' := gzr_frozenStep_shrinkExtra (fun b hb => by
    have e : b = ob := by simp [PtrBlock] at hb; exact hb.symm
    subst e
    refine ⟨Or.inl hobO, fun blk hb' => ?_⟩
    obtain ⟨blk', h1, hk, _⟩ := S1.2.1.owned_heap b hobO
    rw [h1] at hb'; cases hb'; rw [hk]; decide) P
  exact ⟨P', gzr_stepPre_of_post P'.1⟩

end Zlib.Proof.Gzread
