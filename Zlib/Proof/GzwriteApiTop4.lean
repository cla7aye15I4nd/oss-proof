import Zlib.Proof.GzwriteApiTop3
import Zlib.Proof.GzwriteLowerAll
import Zlib.Proof.GzwriteApiSetp3

/-! # Round-4 bundle (`Zlib.Proof.GzwriteApiTop4`)

`gz_write` is closed (`gzwwWriteSpec h userExt hW3 I Zc Cc`, `GzwriteApiTop3`), hence `gzwrite`, `gzfwrite`, `gzputs`.
The lower layer is instantiated from `GzwriteLowerAll` (`gzInitSpecCWr`, `gzZeroSpecCF`, `gzCompSpecC2`,
`gzVacateSpecCF`); the frozen `gz_comp` field is derived from `gzCompSpecC2` (`gzwwCompF`, with the frozen
stack / drop lemmas below).

`frozenGzwriteSpecsR4 h userExt hInit2 D R hLFO hFin hVP hCW hW3 hW10 DP HTsp HRpc hgzprintf`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr Zlib.Proof.Gzwrite

theorem gzww_frozenCompPost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m)
    (hpo : FrozenGzCompPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, hstep⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzww_frozenCompPost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzCompPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzCompPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzCompPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, fl0, hargs0, hstep0, _, _, hcase0⟩ := hp
  have hlib0 := hstep0.1
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  obtain ⟨⟨gw, flush, r, gw', hargs, hrv, hr, hpos, hflds, herr, hsz0, hcase, hstep⟩, gwa, fla, gwa', hargsa, hfz⟩ := hpo
  have hgeq : gw.gzBid = gw0.gzBid := by
    rw [hargs0] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1.symm
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid', hgeq]; exact hgz_n
  have hgzw : gw.gzBid ∉ bs := by rw [hgeq]; exact hgz_n
  have hDg : (dropBlks m_after bs).blocks gw'.gzBid = m_after.blocks gw'.gzBid := dropBlks_blocks_not_mem _ _ hgz'
  have hAg : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hgzw
  refine ⟨⟨gw, flush, r, gw', hargs, hrv, hr,
    by rw [readIntField?_congr_block prog.tags hDg, hpos, readIntField?_congr_block prog.tags hAg],
    fun fld hf => by rw [readField?_congr_block prog.tags hDg, hflds fld hf, readField?_congr_block prog.tags hAg],
    fun h1 => by obtain ⟨e, he, hne⟩ := herr h1; exact ⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩,
    fun h0 => hslot.drop_gzStateInvBase hstk (hsz0 (by rw [readNatField?_congr_block prog.tags hAg]; exact h0)),
    gzCompCase_congr (fun _ _ _ => (readField?_congr_block prog.tags hAg).symm)
      (fun _ _ _ => readField?_congr_block prog.tags hDg)
      (fun ib _ he => by
        by_cases hb : ib ∈ bs
        · rw [dropBlks_blocks_mem _ _ hb, hslot.abs_clean ib hb]
        · rw [dropBlks_blocks_not_mem _ _ hb, he]; exact hslot.agree ib hb)
      (fun sz nI aI hsz hpos hni hav haI ib ioff hnI => ?_) hcase,
    hstep.drop hslot hstk hlib0⟩, gwa, fla, gwa', hargsa, hfz.drop hslot hstk hlib0⟩
  · rcases hcase0 with h0 | ⟨sz0, nI0, aI0, hsz0', _, hni0, hav0, hrd0, _⟩
    · rw [← hgeq, hsz] at h0; cases h0; omega
    · rw [← hgeq, hni] at hni0; cases hni0
      rw [← hgeq, hav] at hav0; cases hav0
      rcases hrd0 with h | hr
      · omega
      · obtain ⟨b, off, blk, he, hb, _⟩ := hr
        rw [hnI] at he; cases he
        exact dropBlks_blocks_not_mem _ _ (hslot.not_mem_of_some hb)

/-- The frozen `gz_comp` field from the coherent spec. -/
noncomputable def gzwwCompF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0) :=
  Cc.weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1.1.1)
    (fun _ h1 h2 h3 h4 h5 _ hpo => gzww_frozenCompPost_stack ⟨h1, h2, h3, h4, h5⟩ hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzww_frozenCompPost_drop ⟨h1, h2, h3, h4, h5⟩
      (gzww_frozenCompPost_stack ⟨h1, h2, h3, h4, h5⟩ hpo).2.1 hp hpo)

/-- The `gzsetparams` call environment: `gzwaSpecs` plus `deflateParams` (against its frozen pre / post). -/
noncomputable def gzwaSetpSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))
    (DP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (gzwaSpecs h userExt Zc Cc) DP.spec

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))
    (DP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0))

theorem gzwaSetpSpecs_err : (gzwaSetpSpecs h userExt Zc Cc DP).toContracts "gz_error" =
    some (gz_errorCoreSpec h userExt).spec.toCallContract := by
  have h1 : gzwaSetpSpecs h userExt Zc Cc DP "gz_error" = some (gz_errorCoreSpec h userExt).spec := by
    dsimp only [gzwaSetpSpecs, gzwaSpecs]
    rw [SpecEnv.insert_ne _ _ (by rw [DP.sym_eq]; decide), SpecEnv.insert_ne _ _ (by rw [Cc.sym_eq]; decide),
      SpecEnv.insert_ne _ _ (by rw [Zc.sym_eq]; decide)]
    exact (gz_errorCoreSpec h userExt).insert_lookup _
  simp [SpecEnv.toContracts, h1]

theorem gzwaSetpSpecs_zero : (gzwaSetpSpecs h userExt Zc Cc DP).toContracts "gz_zero" = some Zc.spec.toCallContract := by
  have h1 : gzwaSetpSpecs h userExt Zc Cc DP "gz_zero" = some Zc.spec := by
    dsimp only [gzwaSetpSpecs, gzwaSpecs]
    rw [SpecEnv.insert_ne _ _ (by rw [DP.sym_eq]; decide), SpecEnv.insert_ne _ _ (by rw [Cc.sym_eq]; decide)]
    exact Zc.insert_lookup _
  simp [SpecEnv.toContracts, h1]

/-- **`gzsetparams` body spec** from the narrowed tail `GzwaSetpTail3Hyp` (the `size` block, the stores). -/
noncomputable def gzwaSetpSpec (HZr : GzwaZeroRestHyp prog gEnv m0 os0)
    (HT3 : GzwaSetpTail3Hyp prog gEnv m0 os0 (gzwaSetpSpecs h userExt Zc Cc DP).toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzsetparams
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  gzwaSpecOfVC (gzwaSetpSpecs h userExt Zc Cc DP) gzwriteTU_fn_gzsetparams {} h.prog_fns_gzsetparams
    (fun q hq => by simp only [gzwriteTU_fn_gzsetparams, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl)
    rfl (fun _ _ _ _ hx => hx)
    (gzwa_setp_vc h userExt _ (gzwa_setp_tail h userExt Zc (gzwaSetpSpecs_err h userExt Zc Cc DP)
      (gzwaSetpSpecs_zero h userExt Zc Cc DP) HZr HT3))

end

/-- **Round-4 bundle.** -/
noncomputable def frozenGzwriteSpecsR4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (hVP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzvprintf
      (GzVprintfPre prog gEnv m0 os0) (FrozenGzVprintfPost prog gEnv m0 os0))
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (HPT : GzwaFrozenWriteTightHyp prog gEnv m0 os0) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (HZr : GzwaZeroRestHyp prog gEnv m0 os0)
    (hW10 : GzwaZlibInvGap prog gEnv m0 os0)
    (DP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0))
    (HTsp : GzwaSetpTail3Hyp prog gEnv m0 os0
      (gzwaSetpSpecs h userExt (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin)
        (gzCompSpecC2R h userExt hInit2 D R hLFO hFin) DP).toContracts)
    (HRpc : GzwaPutcRestHyp prog gEnv m0 os0
      (gzwaSpecs h userExt (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin)
        (gzCompSpecC2R h userExt hInit2 D R hLFO hFin)).toContracts)
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsR3 h userExt (gzInitSpecCWr h userExt hInit2) (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin)
    (gzCompSpecC2 h userExt hInit2 D R hLFO hFin) (gzwwCompF (gzCompSpecC2 h userExt hInit2 D R hLFO hFin))
    (gzInitSpecCWrR h userExt hInit2) (gzCompSpecC2R h userExt hInit2 D R hLFO hFin)
    (gzVacateSpecCF h userExt hInit2 D R hLFO hFin) hVP hCW HPT HWr HZr hW10
    (gzwaSetpSpec h userExt _ _ DP HZr HTsp) (gzwaPutcSpecOf h userExt _ HRpc) hgzprintf

end Zlib.Proof.GzwriteApi
