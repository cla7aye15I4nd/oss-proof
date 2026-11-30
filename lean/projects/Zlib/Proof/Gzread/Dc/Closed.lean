import Zlib.Proof.Gzread.Dc.Trail2

/-! # `gz_decomp` (4): the `junk == 1` trailer exit and the closed spec (`Zlib.Proof.GzreadDcClosed`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_exitSt_trail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {aout : Nat} {mB mC mE : Mem}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    (hS : GzdExitSt prog gEnv m0 os0 m os gw had ob ooff m2 os2 gw2 aout)
    (hmut1 : MemMutRange m2 mB gw.gzBid 144 148)
    (hai : readNatField? prog.tags mB (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hmut2 : MemMutRange mB mC gw.gzBid 88 92)
    (heof : readIntField? prog.tags mC (.ptr gw.gzBid 0) "gz_state" "eof" = some 1)
    (hmut3 : MemMutRange mC mE gw.gzBid 72 76)
    (hhow : readIntField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" "how" = some 0) :
    GzdExitSt prog gEnv m0 os0 m os gw had ob ooff mE os2 gw2 aout ∧
      readNatField? prog.tags mE (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 ∧
      readIntField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" "eof" = some 1 := by
  obtain ⟨S2, F2, hao, hle, hno, hrd, hpor, hdj, hsz, hhave, hpos, hskip, hout, hin, hb1, hb2⟩ := hS
  have hg2 : gw2.gzBid = gw.gzBid := F2.1.2.2.1
  obtain ⟨sz, hsz0, hsz8⟩ := hE.2.1
  rw [← hg2] at hmut1 hai hmut2 heof hmut3 hhow
  obtain ⟨P3, F3, hZS, hGS, hGF, haiE, heofE, hoth⟩ := gzd_stepPre_trail h S2 (by rw [hg2, hsz]; exact hsz0)
    (by omega) (by rw [hg2]; exact hhave) hmut1 hai hmut2 heof hmut3 hhow
  rw [hg2] at hZS hGS hGF haiE heofE hoth
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hE.1.2.1.owned_heap b hb; rw [h1]; rfl
  have hkb : mE.blocks ob = m2.blocks ob := hoth ob (fun e => hdj (Or.inl (e.trans hg2.symm)))
  refine ⟨⟨P3, gzd_stepPost_mono (fun b hb => by rcases hb with hb | hb; exact hb; exact hb.elim)
      (gzd_stepPost_trans hown F2 F3),
    (gzd_readNat_congr (hZS "avail_out" (by decide))).trans hao, hle, (hZS "next_out" (by decide)).trans hno, ?_,
    gzd_por_congr hkb hpor, hdj,
    (gzd_readNat_congr (hGS "size" (by decide) (by decide) (by decide))).trans hsz,
    (gzd_readNat_congr (hGF "have")).trans hhave, (gzd_readInt_congr (hGF "pos")).trans hpos,
    (gzd_readInt_congr (hGS "skip" (by decide) (by decide) (by decide))).trans hskip, hout, hin, hb1, hb2⟩,
    haiE, heofE⟩
  rcases hrd with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (gzd_readable_congr hkb h0)

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

theorem gzd_restK (strict : Bool) : GzdRestK h userExt A Inf strict where
  junk := fun m os gwE had ob ooff n _ _ _ _ _ hE _ _ _ _ _ _ _ _ _ gwD _ _ hX _ _ _ _ => by
    intro m1 hz1 hmut1
    have hg : gwD.gzBid = gwE.gzBid := hX.2.1.1.2.2.1
    have hheap := hX.1.2.1.2.1
    obtain ⟨_, _, _, hpath⟩ := hX.1.2.1.2.2.1
    have hgzown : gwD.gzBid ∈ gwD.ownedList := by simp [GzWitness.ownedList]
    have hne0 := (hX.1.2.2.2.1 _ hgzown).2
    rw [← hX.1.1.2.2.errnoBlkEq, hg] at hne0
    rw [hg] at hheap hpath
    obtain ⟨gzb, hgzb, _⟩ := id hheap
    obtain ⟨b1, hb1, hm1⟩ := gzd_mut_meta hmut1 hgzb
    have hheap1 := gzd_heap_meta hgzb hb1 hm1 hheap
    have hpath1 := (gzd_mut_gs_exc h hmut1 hgzb hne0 "strm" (by decide) (by decide : "path" ≠ "strm")).trans hpath
    refine ⟨FieldVals.empty, gzState_to_structAt_empty h hheap1 hpath1, fun m2 hs2 hmut2 m3 hs3 hmut3 => ?_⟩
    have hai1 : readNatField? prog.tags m1 (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
      have e := gzL_structAt_readField? hz1 rfl (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
        (FieldVals.set_self _ _ _)
      rw [gzdZ, gzd_h136] at e
      unfold readNatField?; rw [e]; rfl
    have heof2 : readIntField? prog.tags m2 (.ptr gwE.gzBid 0) "gz_state" "eof" = some 1 :=
      (gzd_readInt_of_structAt hs2 (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
        (FieldVals.set_self _ _ _)).trans (by decide)
    have hhow3 : readIntField? prog.tags m3 (.ptr gwE.gzBid 0) "gz_state" "how" = some 0 :=
      (gzd_readInt_of_structAt hs3 (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)
        (FieldVals.set_self _ _ _)).trans (by decide)
    obtain ⟨hX3, hai3, heof3⟩ := gzd_exitSt_trail h hE hX hmut1 hai1 hmut2 heof2 hmut3 hhow3
    exact gzd_tail_of _ h (gzd_tailObl_exit h userExt A Inf hE hX3 ⟨0, hhow3, Or.inl rfl⟩
      (fun _ _ => Or.inl ⟨⟨1, heof3, by decide⟩, hai3⟩) (fun h1 => absurd h1 (by decide)))

/-- **`gz_decomp` closed**: against the coherent post, for the callee environment of `gz_avail` (`A`) and
`inflate` (`Inf`), modulo only the `err`-range clause `hErr` of the `GZ_READ` invariant. -/
noncomputable def gzdDecompSpecCoh (hErr : GzdErrRange prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCohK h userExt A Inf hErr (gzd_restK h userExt A Inf false) (gzd_restK h userExt A Inf true)

omit h userExt A Inf in
/-- Frozen-typed corollary of the closed spec: its post (`FrozenGzDecompPostCoh`) implies `FrozenGzDecompPost`. -/
theorem gzdDecompSpecCoh_frozen {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzDecompPre prog gEnv m0 os0 m os args) (hq : FrozenGzDecompPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzDecompPost prog gEnv m0 os0 m os args ret m' os' :=
  gzdDecompSpec_frozenPost hp hq

end

end Zlib.Proof.GzreadDc
