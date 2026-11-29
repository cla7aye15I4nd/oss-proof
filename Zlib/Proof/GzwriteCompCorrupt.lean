import Zlib.Proof.GzwriteErrLitF

/-! # `gz_error` exits of the compressed loop (`Zlib.Proof.GzwriteCompCorrupt`)

`gzw_cl_postM1`: from a loop state `m'` (invariant `GzwCLI`) and a relaxed frozen `gz_error` step `m' → m2` that
keeps the `z_stream` and the `gz_state` fields outside `msg`/`err`, the `gz_comp` post with return `-1`.
`gzw_cl_corrupt`: the `Z_STREAM_ERROR` exit `gz_error(state, Z_STREAM_ERROR, "internal error: deflate stream
corrupt"); return -1;` (segment d), i.e. `GzwCLCorruptHyp`. -/

namespace Zlib.Proof.Gzwrite
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

theorem gzw_cl_postM1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {mE : Mem} {osE : OSState} {gw : GzWitness} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    {m' : Mem} {os' : OSState} {m2 : Mem} {os2 : OSState} {gwY0 gw2 : GzWitness}
    (hpre : GzCompPre prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush])
    (hE : GzwCompLoopEntry prog gEnv m0 os0 mE osE gw.gzBid flush mm osm)
    (hli' : GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m' os')
    (hg0 : gwY0.gzBid = gw.gzBid) (hinv0 : GzStateInvBase true true false prog.tags gEnv m' gwY0)
    (Terr : FrozenGzWriteStepPostCore false prog gEnv m0 os0 m' os' gwY0 m2 os2 gw2)
    (hin2 : gw2.in? = gwY0.in?)
    (herr : ∃ e', readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "err" = some e' ∧ e' ≠ 0)
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 120 →
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld)
    (hS : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hX : ∀ fld, fld ∈ (["have", "next", "pos"] : List String) →
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" fld)
    (hB : ∀ b, (m'.blocks b).isSome = true → b ≠ gw.gzBid → b ≠ os'.errnoBlk → gwY0.msg? ≠ some b →
      os'.strerrorBlk ≠ some b → m2.blocks b = m'.blocks b) :
    GzCompPostC prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2 := by
  have hli0 := hli'
  have hE0 := hE
  obtain ⟨gwE, gwX, hgE, hgX, F, hS0, _, hposE, hflE, _, _, _⟩ := hE
  obtain ⟨_, _, gwM, gwY, szL, hgM, hgY, hpM, T2, hinY, hibY, hszmm, hsz', h8, hinF', hrel', hpos', hfl', _, hrd, hrds⟩ := hli0
  have hMX : gwM = gwX := gzw_gw_unique hpM.2.1 F.1.2.2.2.2.2.1 (hgM.trans hgX.symm) hpM.2.2.1
  subst hMX
  have hY0 : gwY0 = gwY := gzw_gw_unique hinv0 T2.1.2.2.2.2.2.1 (hg0.trans hgY.symm)
    (by rw [hg0, ← hgY]; exact T2.1.2.2.2.2.2.2.1)
  subst hY0
  have T := gzw_frozenStepPost_trans (gzw_frozenStepPost_trans F T2) Terr
  have hg2 : gw2.gzBid = gw.gzBid := Terr.1.2.2.2.1.trans hg0
  have hlib' := T2.1.1
  have hfresh := T2.1.2.2.2.2.2.2.2.1
  have hnd := hinv0.1
  have hargsE : [Val.ptr gw.gzBid 0, .int .i32 flush] = [.ptr gwE.gzBid 0, .int .i32 flush] := by rw [hgE]
  have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
  -- blocks the error call keeps: those off `gz_state`, `errno` and the old message
  have hsv := T2.1.2.2.2.2.2.2.2.2.2.1
  have hBe : ∀ b, (m'.blocks b).isSome = true → b ≠ gw.gzBid → b ≠ os0.errnoBlk → gwY0.msg? ≠ some b →
      os'.strerrorBlk ≠ some b → m2.blocks b = m'.blocks b :=
    fun b hs h1 h2 h3 h4 => hB b hs h1 (by rw [hlib'.2.2.errnoBlkEq]; exact h2) h3 h4
  refine ⟨⟨⟨⟨gwE, flush, BitVec.ofInt 32 (-1), gw2, hargsE, rfl, Or.inr (by decide), ?_, fun fld hf => ?_,
    fun _ => ?_, fun h0 => ?_, fun sz nI aI hs hp hni hai => ?_, T.1⟩, gwE, flush, gw2, hargsE, T⟩,
    fun gz' sz' hh hs hp => ?_⟩, fun gwQ flQ hargsQ hpQ szQ hszQ hposQ => ?_⟩
  · rw [hg2]; unfold readIntField?; rw [hX "pos" (by simp)]
    have := hpos'; unfold readIntField? at this; rw [this, hgE]; have := hposE; unfold readIntField? at this; exact this
  · rw [hg2, hgE]
    rw [← hflE fld hf, ← hfl' fld hf]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hG _ _ (by gz_schema_field_tac) (by decide)
  · obtain ⟨e', he, hne⟩ := herr; exact ⟨e', by rw [hg2]; exact he, hne⟩
  · -- first call: the input clause carries to `m2`
    rw [hgE] at h0
    have hI := gzw_cl_exitIn mE osE gw flush mm osm m' os' hpre hE0 hli' h0 gwY0 hg0 hinv0
    have hmode' := T2.1.2.2.2.2.2.2.1
    rw [hgY] at hmode'
    obtain ⟨ib, blk, nI, a, hinw, hinf, hblk, _, hni, hav, hcl⟩ :=
      gzw_inClause_of_inv hI (by rw [hg0]; exact hmode') (by rw [hg0]; exact hsz') (by omega)
    have hib_own : ib ∈ gwY0.ownedList := by simp [GzWitness.ownedList, hinw]
    have hib2 : m2.blocks ib = m'.blocks ib := hBe ib (by rw [hblk]; rfl)
      (fun e => gzw_ne_in hnd hinw (b := gwY0.gzBid) (by simp [GzWitness.ownedList]) (by rw [hg0, e]))
      (hfresh ib hib_own).2 (fun e => gzw_ne_in hnd hinw (b := ib) (by simp [GzWitness.ownedList, e]) rfl)
      (fun hs => (hsv ib hs).1 hib_own)
    have hsz2 : readNatField? prog.tags m2 (.ptr gw2.gzBid 0) "gz_state" "size" = some szL := by
      rw [hg2]; unfold readNatField? at hsz' ⊢; rw [hG "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz'
    have hin2' : readField? prog.tags m2 (.ptr gw2.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
      rw [hg2, hG "in" _ (by gz_schema_field_tac) (by decide), ← hg0]; exact hinf
    have U := gzw_frozen_upgrade_clause Terr (sz := szL) (ib := ib) hsz2 (by omega) hin2'
      (fun blk' hb' => by
        rw [hib2, hblk] at hb'; cases hb'
        refine ⟨nI, a, by rw [hg2, hS "next_in" _ (by gz_schema_field_tac), ← hg0]; exact hni,
          by rw [hg2]; unfold readNatField? at hav ⊢; rw [hS "avail_in" _ (by gz_schema_field_tac), ← hg0]; exact hav, hcl⟩)
    exact U.1.2.2.2.2.2.1
  · rw [hgE] at hs hni hai
    obtain ⟨hpE, hinX, hibX, hszX, hinFX, hniE, haiE⟩ := hS0 sz hs hp
    obtain ⟨nI', aI', hni', hai', hle, heq, hlt⟩ := hrel' nI aI (by rw [hniE]; exact hni) (by rw [haiE]; exact hai)
    refine ⟨hin2.trans (hinY.trans hinX), ?_, fun ib hi => ?_, nI', aI',
      by rw [hg2, hS "next_in" _ (by gz_schema_field_tac)]; exact hni',
      by rw [hg2]; unfold readNatField? at hai' ⊢; rw [hS "avail_in" _ (by gz_schema_field_tac)]; exact hai',
      hle, heq, fun hl => ?_, fun _ h1 => absurd h1 (by decide)⟩
    · rw [hg2]; unfold readNatField? at hsz' ⊢; rw [hG "size" _ (by gz_schema_field_tac) (by decide), hsz']
      rw [hszX] at hszmm; cases hszmm; rfl
    · have hiY : gwY0.in? = some ib := by rw [hinY, hinX]; exact hi
      have hb' : (m'.blocks ib).isSome = true := by
        rw [hibY ib (by rw [hinX]; exact hi), hibX ib hi]
        obtain ⟨blk, hblk, _⟩ := hpE.2.1.owned_heap ib (by simp [GzWitness.ownedList, hi]); rw [hblk]; rfl
      rw [hBe ib hb' (fun e => gzw_ne_in hnd hiY (b := gwY0.gzBid) (by simp [GzWitness.ownedList]) (by rw [hg0, e]))
        (hfresh ib (by simp [GzWitness.ownedList, hiY])).2
        (fun e => gzw_ne_in hnd hiY (b := ib) (by simp [GzWitness.ownedList, e]) rfl)
        (fun hs => (hsv ib hs).1 (by simp [GzWitness.ownedList, hiY]))]
      exact (hibY ib (by rw [hinX]; exact hi)).trans (hibX ib hi)
    · obtain ⟨ib, ioff, h1, hib, h2, h3⟩ := hlt hl
      refine ⟨ib, ioff, h1, h2, ?_⟩
      obtain ⟨_, hrdc⟩ := hrd
      rcases h3 with h0 | hR
      · exact Or.inl h0
      rcases hrdc nI' aI' hni' hai' with h0 | ⟨_, hDj⟩
      · exact Or.inl h0
      rcases hrds nI' aI' hni' hai' with h0 | hSd
      · exact Or.inl h0
      · right
        obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := hR
        have hbad := hDj b (by rw [hp]; rfl)
        refine ⟨b, off, blk, hp, ?_, hin, hby⟩
        rw [hBe b (by rw [hb]; rfl) (fun e => hbad (Or.inl e)) (fun e => hbad (Or.inr (Or.inl e)))
          (fun e => hbad (Or.inr (Or.inr (Or.inr (Or.inr e))))) (hSd b (by rw [hp]; rfl))]
        exact hb
  · simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hh
    subst hh
    obtain ⟨_, _, _, _, hinFX, _, _⟩ := hS0 sz' hs hp
    rw [hG "in" _ (by gz_schema_field_tac) (by decide), hinF', hinFX]
  · have hgQ : gwQ.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsQ; exact hargsQ.1.symm
    rw [hgQ] at hszQ
    obtain ⟨hpE, hinX, hibX, _, _, _, _⟩ := hS0 szQ hszQ hposQ
    exact gzw_compCoh_of_own hargsE hpE (hg2.trans hgE.symm) (hin2.trans (hinY.trans hinX))
      (fun ib hi => by
        have hiY : gwY0.in? = some ib := by rw [hinY, hinX]; exact hi
        have hb' : (m'.blocks ib).isSome = true := by
          rw [hibY ib (by rw [hinX]; exact hi), hibX ib hi]
          obtain ⟨blk, hblk, _⟩ := hpE.2.1.owned_heap ib (by simp [GzWitness.ownedList, hi]); rw [hblk]; rfl
        rw [hBe ib hb' (fun e => gzw_ne_in hnd hiY (b := gwY0.gzBid) (by simp [GzWitness.ownedList]) (by rw [hg0, e]))
          (hfresh ib (by simp [GzWitness.ownedList, hiY])).2
          (fun e => gzw_ne_in hnd hiY (b := ib) (by simp [GzWitness.ownedList, e]) rfl)
          (fun hs => (hsv ib hs).1 (by simp [GzWitness.ownedList, hiY]))]
        exact (hibY ib (by rw [hinX]; exact hi)).trans (hibX ib hi)) T gwQ flQ hargsQ hpQ szQ (by rw [hgQ]; exact hszQ) hposQ

/-- **Segment (d)**: the `Z_STREAM_ERROR` exit. -/
theorem gzw_cl_corrupt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    GzwCLCorruptHyp prog gEnv m0 os0 := by
  intro mE osE gw flush hpre mm osm hE mp osp hli m' os' hpo sb hle base
  have hli' := gzw_cli_deflStep h hli hpo
  have hli0 := hli'
  obtain ⟨_, _, gwM, gwY, _, _, hgY, _, T2, _⟩ := hli0
  have hP := gzw_pre_of_post T2.1
  have L := gzwF_errLit_step h hP (ev := BitVec.ofInt 32 (-2)) (by decide) (by decide) gzwCorruptMsg (by decide) (by decide)
    sb hle base
  obtain ⟨L1, L2⟩ := L
  rw [hgY] at L1
  refine ⟨L1, fun rv2 m2 os2 hpo2 => ?_⟩
  obtain ⟨hos2, nm, F, herr, hG, hS, hX, hB⟩ := L2 rv2 m2 os2 (by rw [hgY]; exact hpo2)
  subst hos2
  rw [hgY] at herr hG hS hX
  exact gzw_cl_postM1 hpre hE hli' hgY T2.1.2.2.2.2.2.1 F rfl herr (fun fld fd hf hle => hG fld fd hf (Or.inr hle)) hS hX
    (fun b hs h1 h2 h3 _ => hB b hs (by rw [hgY]; exact h1) h2 h3)

/-- **`gz_comp` against `GzCompPostC`**: remaining only the pending-output segment `HF` (a+b) and the two
`deflate` facts. -/
noncomputable def gzCompSpec11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpec10 h userExt hInit2 D R hLFO hFin HF (gzw_cl_corrupt h)

end Zlib.Proof.Gzwrite
