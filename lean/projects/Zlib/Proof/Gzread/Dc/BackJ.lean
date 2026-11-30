import Zlib.Proof.Gzread.Dc.BackEdge

/-! # `gz_decomp` (3): `GzdOblJ` after `inflate`: the `Z_OK` back edge proved, other outcomes as hypotheses
(`Zlib.Proof.GzreadDcBackJ`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_oblJ_back {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    {strict : Bool} {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64} {n : Nat}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    {mC : Mem} {osC : OSState} {gwC : GzWitness} {aoutC ainC : Nat}
    (hSC : GzdState prog gEnv m0 os0 m os gw had ob ooff mC osC gwC aoutC)
    (hainC : readNatField? prog.tags mC (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some ainC)
    (hM : strict = true → ∃ rb, osC.readBudget = some rb ∧ gzrDecompMeas rb aoutC ainC ≤ n)
    {r : BitVec 32} {m' : Mem} {os' : OSState}
    (hL : GzrInflatePostL prog gEnv m0 os0 mC osC [.ptr gw.gzBid 136, .int .i32 (BitVec.ofInt 32 0)]
      (.int .i32 r) m' os')
    (HX : r.toInt ≠ 0 → GzdOblJ (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n) r m' os')
    (HT : r.toInt = 0 → readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some 0 →
      ∀ m'', MemMutRange m' m'' gw.gzBid 68 72 →
        readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "junk" = some 0 →
        GzdTail (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n)
          ((gzdCtxOf h userExt A Inf strict m os gw.gzBid had n).st (.int .i32 r) m'' os')) :
    GzdOblJ (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n) r m' os' := by
  by_cases hrn : r.toInt ≠ 0
  · exact HX hrn
  have hr : r.toInt = 0 := Classical.byContradiction hrn
  have r0 : r = 0 := BitVec.eq_of_toInt_eq (by rw [hr]; rfl)
  subst r0
  have hSC0 := hSC
  obtain ⟨S, F, haoC, _, hleC, hno, _, _, _, hdj, hsz, _, hhave, _, _, _, _, _, _, _⟩ := hSC
  have hg : gwC.gzBid = gw.gzBid := F.1.2.2.1
  obtain ⟨sz, hsz0, _⟩ := hE.2.1
  have hsz1 : readNatField? prog.tags mC (.ptr gwC.gzBid 0) "gz_state" "size" = some sz := by
    rw [hg, hsz]; exact hsz0
  obtain ⟨ao', hao', hle', _⟩ := gzd_inflate_aout haoC hainC hL
  obtain ⟨hr32, ha32⟩ := gzd_readU32_strm h (Or.inr rfl) hao'
  have hL' := hL
  rw [← hg] at hL'
  obtain ⟨hos, _, iw', _, _, hGS, hGF, hpre'⟩ := gzd_stepPre_after_inflate h S hsz1 (by omega)
    (by rw [hg]; exact hhave) (by rw [hg]; exact hno) hdj hL'
  subst hos
  have hszm' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by
    rw [← hg, gzd_readNat_congr (hGS "size" (by decide))]; exact hsz1
  have hpre'' : GzReadStepPre prog gEnv m0 os0 m' os' { gwC with stream? := some (.inl iw') } := hpre'
  obtain ⟨vals, _, _, _, hsat, _⟩ := gzd_readsE h hpre'' (by show readNatField? _ _ (.ptr gwC.gzBid 0) _ _ = _; rw [hg]; exact hszm') (by omega)
  rw [show ({ gwC with stream? := some (.inl iw') } : GzWitness).gzBid = gw.gzBid from hg] at hsat
  refine ⟨ao', vals, hr32, ha32, hsat, fun hlt m'' hs'' hmut => ?_, fun hnlt => ?_⟩
  · have hmutG : MemMutRange m' m'' gw.gzBid 68 72 := hmut
    have hlt' : ao' < had := hlt
    have hj : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "junk" = some 0 :=
      gzd_readInt_of_structAt hs'' (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _) (FieldVals.set_self _ _ _)
    by_cases hz : ao' = 0
    · subst hz
      have hhm' : readNatField? prog.tags m' (.ptr gwC.gzBid 0) "gzFile_s" "have" = some 0 := by
        rw [gzd_readNat_congr (hGF "have"), hg]; exact hhave
      have hmut' : MemMutRange m' m'' ({ gwC with stream? := some (.inl iw') } : GzWitness).gzBid 68 72 := by
        show MemMutRange m' m'' gwC.gzBid 68 72; rw [hg]; exact hmut
      have hj' : readIntField? prog.tags m'' (.ptr ({ gwC with stream? := some (.inl iw') } : GzWitness).gzBid 0)
          "gz_state" "junk" = some 0 := by show readIntField? _ _ (.ptr gwC.gzBid 0) _ _ = _; rw [hg]; exact hj
      obtain ⟨P3, _⟩ := gzd_stepPre_junk h hpre'' (by show readNatField? _ _ (.ptr gwC.gzBid 0) _ _ = _; rw [hg]; exact hszm')
        (by omega) hhm' hmut' hj'
      obtain ⟨gzb, hgzb, _⟩ := hpre''.2.1.2.1
      have hne : gwC.gzBid ≠ os'.errnoBlk := by
        rw [hpre''.1.2.2.errnoBlkEq]; exact (hpre''.2.2.2.1 _ (by simp [GzWitness.ownedList])).2
      rw [hg] at hgzb hne
      have hsz3 : readNatField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by
        rw [gzd_readNat_congr (gzd_junk_gs h hmutG hgzb hne (by decide))]; exact hszm'
      have hEr := gzd_readsE h P3 (by show readNatField? _ _ (.ptr gwC.gzBid 0) _ _ = _; rw [hg]; exact hsz3) (by omega)
      rw [show ({ gwC with stream? := some (.inl iw') } : GzWitness).gzBid = gw.gzBid from hg] at hEr
      have hr0'' := (gzd_readU32_strm h (Or.inr rfl)
        (by rw [gzd_readNat_congr (gzd_junk_zs h hmutG hgzb hne "avail_out")]; exact hao')).1
      exact gzd_oblD_r0 _ hEr ⟨0, hr0'', by decide, fun h0 => absurd rfl h0, fun _ => HT hr hao' m'' hmutG hj⟩
    · obtain ⟨_, gw2, hS2, a2, ha2, ha2le, hprog⟩ := gzd_state_inflate h hE hSC0 hainC hL hr hao' (by omega)
      obtain ⟨hS3, hai3⟩ := gzd_state_junk h hE hS2 hlt' hs'' hmutG
      have ha3 : readNatField? prog.tags m'' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a2 := by
        rw [gzd_readNat_congr hai3]; exact ha2
      have hg3 : gw2.gzBid = gw.gzBid := hS3.2.1.1.2.2.1
      have hEr := gzd_readsE h hS3.1 (by rw [hg3]; rw [hS3.2.2.2.2.2.2.2.2.2.2.1]; exact hsz0) (by omega)
      rw [hg3] at hEr
      obtain ⟨hr3, h3⟩ := gzd_readU32_strm h (Or.inr rfl) hS3.2.2.1
      refine gzd_oblD_r0 _ hEr ⟨ao', hr3, h3, fun _ _ => ?_, fun hh => by rcases hh with hh | hh <;> simp_all⟩
      refine gzd_back_of h userExt A Inf hE hS3 ha3 fun hs => ?_
      obtain ⟨rb, hrb, hle⟩ := hM hs
      exact ⟨rb, hrb, Nat.lt_of_lt_of_le (gzr_decompMeas_inflate ha2le hle' (by
        rcases hprog with p | p
        · exact Or.inl p
        · exact Or.inr p)) hle⟩
  · have hnlt' : ¬ ao' < had := hnlt
    have hpos' : 0 < ao' := by have := hE.2.2.2.2.2.1; omega
    obtain ⟨_, gw2, hS2, a2, ha2, ha2le, hprog⟩ := gzd_state_inflate h hE hSC0 hainC hL hr hao' hpos'
    have hg2 : gw2.gzBid = gw.gzBid := hS2.2.1.1.2.2.1
    have hEr := gzd_readsE h hS2.1 (by rw [hg2]; rw [hS2.2.2.2.2.2.2.2.2.2.2.1]; exact hsz0) (by omega)
    rw [hg2] at hEr
    refine gzd_oblD_r0 _ hEr ⟨ao', hr32, ha32, fun _ _ => ?_, fun hh => by rcases hh with hh | hh <;> simp_all⟩
    refine gzd_back_of h userExt A Inf hE hS2 ha2 fun hs => ?_
    obtain ⟨rb, hrb, hle⟩ := hM hs
    exact ⟨rb, hrb, Nat.lt_of_lt_of_le (gzr_decompMeas_inflate ha2le hle' (by
      rcases hprog with p | p
      · exact Or.inl p
      · exact Or.inr p)) hle⟩

end Zlib.Proof.GzreadDc
