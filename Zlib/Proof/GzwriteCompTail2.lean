import Zlib.Proof.GzwriteCompExit

/-! # Segment (f): `if (flush == Z_FINISH) state->reset = 1; return 0;` (`Zlib.Proof.GzwriteCompTail2`)

`gzw_cli_reset`: the store `state->reset = 1` keeps the loop invariant; `gzw_cl_finishTail` then gives
`GzwCLFinishTailHyp` from the exit-state input clause `GzwCLExitInHyp`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_cli_reset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m' : Mem} {os' : OSState} {m2 : Mem}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m' os') (hmut : MemMutRange m' m2 gz 104 108)
    (hr : readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "reset" = some 1) :
    GzwCLI prog gEnv m0 os0 gz flush mm osm m2 os' := by
  obtain ⟨hf0, hf5, gwM, gwY, sz, hgM, hgY, hpM, T2, hinY, hibY, hszmm, hsz', h8, hinF, hrel, hpos', hfl', hdir', hrd, hrds⟩ := hli
  subst hgY
  have inv := T2.1.2.2.2.2.2.1
  have hmode := T2.1.2.2.2.2.2.2.1
  have hlib := T2.1.1
  have hfresh := T2.1.2.2.2.2.2.2.2.1
  have hnd := inv.1
  have hgz_own : gwY.gzBid ∈ gwY.ownedList := by simp [GzWitness.ownedList]
  have hne_err : gwY.gzBid ≠ os'.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgz_own).2
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := inv.2.1
  have E : OSLocalEffect m' m2 os' os' [(gwY.gzBid, 104, 108)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m' os' _).step_range_mem hmut (by rw [hgzb]; rfl) (.head _) (Nat.le_refl _) (Nat.le_refl _)
  have G : ∀ fld fd, gzStateSchema.field? fld = some fd → fld ≠ "reset" →
      readField? prog.tags m2 (.ptr gwY.gzBid 0) "gz_state" fld = readField? prog.tags m' (.ptr gwY.gzBid 0) "gz_state" fld :=
    fun fld fd hf hnr => readField?_gz_of_osLocalEffect h E hgzb hne_err id (fun _ => rfl) hf (fun r hr _ => by
      have := gzw_gzstate_field_reset hf hnr
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have Z : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m2 (.ptr gwY.gzBid 136) "z_stream_s" fld = readField? prog.tags m' (.ptr gwY.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf => readField?_strm_of_osLocalEffect h E hgzb hne_err id (fun _ => rfl) hf (fun r hr _ => by
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  obtain ⟨Xa, Xb⟩ := gzw_readField_x_of_eff h E hgzb hne_err
  have hd : ∀ r ∈ [(gwY.gzBid, 104, 108)], r.1 = gwY.gzBid → 24 ≤ r.2.1 := fun r hr _ => by
    simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega
  have X : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
      readField? prog.tags m2 (.ptr gwY.gzBid 0) "gzFile_s" fld = readField? prog.tags m' (.ptr gwY.gzBid 0) "gzFile_s" fld := by
    intro fld hf
    rcases hf with rfl | rfl | rfl
    · exact Xa (fun r hr hrb => Nat.le_trans (by decide) (hd r hr hrb)) _ (Or.inl rfl)
    · exact Xa (fun r hr hrb => Nat.le_trans (by decide) (hd r hr hrb)) _ (Or.inr rfl)
    · exact Xb hd
  have hblk : ∀ b, b ≠ gwY.gzBid → m2.blocks b = m'.blocks b := fun b hb => hmut.2.1 b hb
  have hnd' := hnd
  dsimp only [GzWitness.ownedList] at hnd'
  have htl : ∀ b, b ∈ (gwY.pathBid :: (gwY.msg?.toList ++ gwY.in?.toList ++ gwY.out?.toList ++
      GzWitness.streamOwnedList gwY.stream?)) → b ≠ gwY.gzBid := fun b hb e =>
    (List.nodup_cons.mp hnd').1 (by rw [← e]; simpa using hb)
  have hszp : 0 < sz := by omega
  obtain ⟨inb, hinw, hinf⟩ := gzw_in_exists inv hmode hsz' hszp
  have hinb : m2.blocks inb = m'.blocks inb := hblk inb (htl inb (by simp [hinw]))
  obtain ⟨gzb2, hgzb2, hme2, _⟩ := hmut.2.2 gzb hgzb
  -- the deflate branch at `m'`
  have inv0 := inv
  obtain ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := inv0
  rw [f3] at hsz'; cases hsz'
  rw [f5] at hdir'; cases hdir'
  rw [f1] at hmode; cases hmode
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hD⟩ := b15 ⟨hszp, rfl⟩
  obtain ⟨_, dw, _, _, _, _, _, hs, _, _, _, _, _, _, hdsi, hgzh, ⟨w, hw, hwnz⟩, hacc, _, _, _, _, _, _, hrs⟩ := hD rfl
  have hdwo : ∀ b ∈ dw.ownedList, b ≠ gwY.gzBid := fun b hb =>
    htl b (by simp [hs, GzWitness.streamOwnedList, hb])
  have hstb : m2.blocks dw.stBid = m'.blocks dw.stBid := hblk _ (hdwo _ (.head _))
  have inv2 : GzStateInvBase true true false prog.tags gEnv m2 gwY :=
    gzwInv_transfer_strm inv f1 f3 hszp hinf (fun fld fd hf _ _ _ hnr => G fld fd hf hnr)
      (fun fld hf => X fld (hf.elim Or.inl (fun h => Or.inr (Or.inl h))))
      (fun s p hs' hp => ⟨s, p, by
          unfold readIntField? at hs' ⊢; rw [G "skip" _ (by gz_schema_field_tac) (by decide)]; exact hs',
        by unfold readIntField? at hp ⊢; rw [X "pos" (Or.inr (Or.inr rfl))]; exact hp, rfl,
        gzw_skip_nonneg inv s hs', Int.le_refl _⟩)
      (fun dw' hst => by
        rw [hs] at hst; injection hst with hst; injection hst with hst; subst hst
        refine ⟨DeflateStateInv.congr_blocks (fun b hb => hblk b (hdwo b hb))
            ⟨Z "state" _ (by gz_schema_field_tac), Z "zalloc" _ (by gz_schema_field_tac),
             Z "zfree" _ (by gz_schema_field_tac), Z "opaque" _ (by gz_schema_field_tac),
             Z "adler" _ (by gz_schema_field_tac)⟩ hdsi,
          by rw [readField?_congr_block prog.tags hstb]; exact hgzh,
          ⟨w, by rw [readIntField?_congr_block prog.tags hstb]; exact hw, hwnz⟩, ?_, hrs.congr_block hstb⟩
        obtain ⟨⟨a1, ha1⟩, ⟨b1', hb1⟩, ⟨c1, hc1'⟩, ⟨d1, hd1⟩⟩ := hacc
        exact ⟨⟨a1, by unfold readNatField? at ha1 ⊢; rw [Z "total_in" _ (by gz_schema_field_tac)]; exact ha1⟩,
          ⟨b1', by unfold readNatField? at hb1 ⊢; rw [Z "total_out" _ (by gz_schema_field_tac)]; exact hb1⟩,
          ⟨c1, by unfold readNatField? at hc1' ⊢; rw [Z "adler" _ (by gz_schema_field_tac)]; exact hc1'⟩,
          ⟨d1, by unfold readIntField? at hd1 ⊢; rw [Z "data_type" _ (by gz_schema_field_tac)]; exact hd1⟩⟩)
      (Z "next_out" _ (by gz_schema_field_tac)) (Z "avail_out" _ (by gz_schema_field_tac))
      ⟨gzb2, hgzb2, hme2.2.2.2.1.trans hgzk, hme2.2.2.1.trans hgzp, by rw [hme2.1]; exact hgzsz,
        by rw [hme2.2.1]; exact hgzal⟩
      (hblk _ (htl _ (.head _)))
      (fun ob ho => hblk ob (htl ob (by simp [ho])))
      (fun mb hm => hblk mb (htl mb (by simp [hm])))
      (fun blk1 hb1 => ⟨blk1, by rw [hinb]; exact hb1, BlockMetaEq.refl _, fun h => by cases h⟩) ⟨1, hr⟩
  have hmode2 : readIntField? prog.tags m2 (.ptr gwY.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at f1 ⊢; rw [G "mode" _ (by gz_schema_field_tac) (by decide)]; exact f1
  have T3 := gzw_frozenStep_local (gzw_pre_of_post T2.1) E
    (fun b ht => by
      obtain ⟨r, hr', hrb⟩ := ht
      simp only [List.mem_singleton] at hr'; subst hr'; rw [← hrb]; exact hgz_own)
    inv2 hmode2 (gzStrmMsgSafe_of_write hmode2)
  have T := gzw_frozenStepPost_trans T2 T3
  refine ⟨hf0, hf5, gwM, gwY, _, hgM, rfl, hpM, T, hinY, fun ib hi => ?_, hszmm, ?_, h8, ?_, fun nI aI hni hai => ?_,
    ?_, fun fld hf => ?_, ?_, ?_, ?_⟩
  · exact (hblk ib (htl ib (by simp [hinY, hi]))).trans (hibY ib hi)
  · unfold readNatField? at f3 ⊢; rw [G "size" _ (by gz_schema_field_tac) (by decide)]; exact f3
  · rw [G "in" _ (by gz_schema_field_tac) (by decide)]; exact hinF
  · obtain ⟨nI', aI', hni', hai', hle, heq, hlt⟩ := hrel nI aI hni hai
    refine ⟨nI', aI', by rw [Z "next_in" _ (by gz_schema_field_tac)]; exact hni',
      by unfold readNatField? at hai' ⊢; rw [Z "avail_in" _ (by gz_schema_field_tac)]; exact hai', hle, heq,
      fun hl => ?_⟩
    obtain ⟨ib, ioff, h1, hib, h2, h3⟩ := hlt hl
    refine ⟨ib, ioff, h1, hib, h2, h3.imp id (fun hR => ?_)⟩
    obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := hR
    have hbg : b ≠ gwY.gzBid := by rw [h2] at hp; cases hp; exact hib.1
    exact ⟨b, off, blk, hp, (hblk b hbg).trans hb, hin, hby⟩
  · unfold readIntField?; rw [X "pos" (Or.inr (Or.inr rfl))]; exact hpos'
  · have hne : fld ≠ "reset" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨fd, hfd⟩ : ∃ fd, gzStateSchema.field? fld = some fd := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by gz_schema_field_tac⟩
    rw [G fld fd hfd hne]; exact hfl' fld hf
  · unfold readIntField? at f5 ⊢; rw [G "direct" _ (by gz_schema_field_tac) (by decide)]; exact f5
  · exact gzw_rd_transfer hrd (Z "next_in" _ (by gz_schema_field_tac))
      (by unfold readNatField?; rw [Z "avail_in" _ (by gz_schema_field_tac)]) (fun b _ hg _ _ _ => hblk b hg)
  · exact gzw_rds_transfer hrds (Z "next_in" _ (by gz_schema_field_tac))
      (by unfold readNatField?; rw [Z "avail_in" _ (by gz_schema_field_tac)])

/-- **Segment (f)** from the exit-state input clause. -/
theorem gzw_cl_finishTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (HIn : GzwCLExitInHyp prog gEnv m0 os0) : GzwCLFinishTailHyp prog gEnv m0 os0 := by
  intro mE osE gw flush mm osm hpre hE m1 os1 m' os' _ _ hli' hf4 m2 hm hr
  have hL2 := gzw_cli_reset h hli' hm hr
  exact gzw_cl_post0 hE hL2 (fun h4 => (h4 (by rw [hf4]; decide)).elim)
    (fun h0 gwY hg inv => HIn mE osE gw flush mm osm m2 os' hpre hE hL2 h0 gwY hg inv)

/-- **`gz_comp` against `GzCompPostC`**: remaining `HF` (segments a+b), `HD` (segments c+d), the exit-state
input clause `HIn` (first call only), and the `deflate` facts `hLFO` / `hFin`. -/
noncomputable def gzCompSpec8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts)
    (HD : GzwCLDeflHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts)
    (HIn : GzwCLExitInHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpec7 h userExt hInit2 D R hLFO hFin HF HD HIn (gzw_cl_finishTail h HIn)

end Zlib.Proof
