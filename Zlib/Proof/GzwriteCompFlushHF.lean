import Zlib.Proof.GzwriteCompCorrupt

/-! # Segments (a)+(b) of the compressed loop: the pending-output block (`Zlib.Proof.GzwriteCompFlushHF`)

`gzw_cl_flush`: `GzwCLFlushHyp` from the pending-output machinery (`gzComp_flushStmt_inv`) with the loop-invariant
facts `HA` / `HEntry` proved here, and the two narrowed obligations
* `GzwCLPendErrHyp` — the `write` failure exit `gz_error(state, Z_ERRNO, zstrerror()); return -1;`,
* `GzwCLPendExitHyp` — the loop exit (`next_out == x.next`) and the refill, into `GzCompFlushOut`. -/

namespace Zlib.Proof.Gzwrite
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

def GzwCLPendErrHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) : Prop :=
  ∀ (mE : Mem) (osE : OSState) (gw : GzWitness) (flush : BitVec 32),
    GzCompPre prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ mm osm, GzwCompLoopEntry prog gEnv m0 os0 mE osE gw.gzBid flush mm osm →
  ∀ m os, GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m os →
    GzPendErrExit prog os0 (gz_errorCoreSpec h userExt).spec.toCallContract
      (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) mE osE
        [.ptr gw.gzBid 0, .int .i32 flush]).onReturn gw.gzBid m os

def GzwCLPendExitHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (mE : Mem) (osE : OSState) (gw : GzWitness) (flush : BitVec 32),
    GzCompPre prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ mm osm, GzwCompLoopEntry prog gEnv m0 os0 mE osE gw.gzBid flush mm osm →
  ∀ m os, GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m os →
  ∀ m' os' o1 o2, GzPendInv prog os0 gw.gzBid flush m os m' os' →
    GzPendPt prog.tags m' gw.gzBid o1 o2 → o1 ≤ o2 →
    ∃ (vals vn : FieldVals) (w : BitVec IntKind.u32.bits) (ob : BlockId) (ao' : Nat),
      StructAt prog.tags m' gw.gzBid 0 gzStateSchema true vals ∧ vals "size" = some (.int .u32 w) ∧
      vals "out" = some (.ptr ob 0) ∧ StructAt prog.tags m' gw.gzBid 136 zStreamSchema true vn ∧
      vn "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao')) ∧ ao' < 2 ^ 32 ∧
      (ao' ≠ 0 → GzCompFlushOut prog gEnv os0 gw.gzBid m os m' os') ∧
      (ao' = 0 → ∀ m3 m4 m5, MemMutRange m' m3 gw.gzBid 168 172 →
        readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some (.int .u32 w) →
        MemMutRange m3 m4 gw.gzBid 160 168 →
        readField? prog.tags m4 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob 0) →
        MemMutRange m4 m5 gw.gzBid 8 16 →
        readField? prog.tags m5 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0) →
        GzCompFlushOut prog gEnv os0 gw.gzBid m os m5 os')

theorem gzw_cli_HA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m os) :
    ∃ vn ao, StructAt prog.tags m gz 136 zStreamSchema true vn ∧
      vn "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao)) ∧ ao < 2 ^ 32 ∧
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao := by
  obtain ⟨hst, ao, hao⟩ := gzw_cli_strm h hli
  have hok_z := zStreamLayoutOK_of_init h
  obtain ⟨hlt, hrv⟩ := readVal_u32_of_readNatField?_schema hok_z rfl
    (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl hao
  exact ⟨_, ao, hst.withField (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) hrv,
    by simp only [FieldVals.set]; rfl, hlt, hao⟩

theorem gzw_cli_pendEntry {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m os) :
    GzPendInv prog os0 gz flush m os m os := by
  have hli0 := hli
  obtain ⟨_, _, _, gwY, _, _, hgY, _, T2, _⟩ := hli0
  have hlib := T2.1.1
  have hsv := T2.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨gwY', sz, outBid, dw, xOff, outOff, avOut, hgY', inv, hfresh, hsz, h8, ho, _, ⟨outBlk, hob, _, _, hosz, hbyo⟩,
    hof, _, _, hxn, hno, hao, hxo, hoa, _⟩ := gzw_cli_defl hli
  have e : gwY' = gwY := gzw_gw_unique inv T2.1.2.2.2.2.2.1 (hgY'.trans hgY.symm)
    (by rw [hgY', ← hgY]; exact T2.1.2.2.2.2.2.2.1)
  subst e
  subst hgY'
  have inv0 := inv
  obtain ⟨hnd, _, ⟨_, _, _, hpath⟩, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, _⟩ := inv0
  have hok_g := gzStateLayoutOK_of_init h
  have hok_z := zStreamLayoutOK_of_init h
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := inv.2.1
  have hX0 : StructAt prog.tags m gwY'.gzBid 0 gzFileSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned (gzFileLayoutOK_of_init h)
      ⟨gzb, hgzb, hgzk, hgzp, Nat.le_trans (by decide) hgzsz, hgzal⟩
      (fun _ hb => isAligned_8_of_readField?_gz_path h hb hpath)
  have hSg := (((gzState_to_structAt_empty h inv.2.1 hpath).withField
      (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f2).2.2).withField
      (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz).2).withField
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hof)
  obtain ⟨hlt, hrva⟩ := readVal_u32_of_readNatField?_schema hok_z rfl
    (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl hao
  have hSz := ((gzw_strm_structAt h inv).withField (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _)
    (readVal_of_readField?_schema hok_z rfl (by gz_schema_field_tac) hno)).withField
    (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) hrva
  have hSx := hX0.withField (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (readVal_of_readField?_schema (gzFileLayoutOK_of_init h) rfl (by gz_schema_field_tac) hxn)
  obtain ⟨eblk, heb, hes, hea, hep, hek⟩ := hlib.2.2.errnoValid
  have heq := hlib.2.2.errnoBlkEq
  rw [heq] at heb
  have hown_out : outBid ∈ gwY'.ownedList := by simp [GzWitness.ownedList, ho]
  have hout_gz : outBid ≠ gwY'.gzBid := (gw_owned_other_ne hnd (b := outBid) (by simp [ho])).2.1
  refine ⟨_, outBid, outOff, xOff, ⟨_, _, _, _, avOut, outBlk, eblk, hSg,
    by simp only [FieldVals.set]; rfl, by simp only [FieldVals.set]; rfl, by simp only [FieldVals.set]; rfl,
    hSz, by simp only [FieldVals.set]; rfl, by simp only [FieldVals.set]; rfl, hlt,
    hSx, by simp only [FieldVals.set]; rfl, hxo, hob, by omega, hout_gz, (hfresh _ hown_out).2,
    (hfresh _ (by simp [GzWitness.ownedList])).2, heq, heb, hes, hea, hep, by rw [hek]; decide,
    fun old ho' => ?_, fun _ _ _ => rfl, Nat.le_refl _, fun blk1 hb1 => ⟨blk1, hb1, BlockMetaEq.refl _, fun _ _ _ => rfl⟩,
    fun blk1 hb1 => ⟨blk1, hb1, BlockMetaEq.refl _⟩, ⟨again, f6⟩, hbyo⟩, rfl⟩
  obtain ⟨h1, _, h3, sblk, hsb, hsk, _⟩ := hsv old ho'
  exact ⟨fun e' => h1 (by rw [e']; simp [GzWitness.ownedList]), fun e' => h3 (e'.trans heq.symm), sblk, hsb,
    by rw [hsk]; decide⟩

/-- **`GzwCLFlushHyp`** from the two narrowed pending-output obligations. -/
theorem gzw_cl_flush {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0)
    (HErr : GzwCLPendErrHyp prog gEnv m0 os0 h userExt) (HX : GzwCLPendExitHyp prog gEnv m0 os0) :
    GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts := by
  intro mE osE gw flush hpre mm osm hE
  exact gzComp_flushStmt_inv h (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m os hli => gzw_cli_HA h hli) (fun m os _ _ hli _ _ => gzw_cli_pendEntry h hli)
    (fun m os hli => HErr mE osE gw flush hpre mm osm hE m os hli)
    (fun m os hli => HX mE osE gw flush hpre mm osm hE m os hli)

end Zlib.Proof.Gzwrite
