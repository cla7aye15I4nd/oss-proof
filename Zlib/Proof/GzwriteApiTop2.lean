import Zlib.Proof.GzwriteApiFwrite2
import Zlib.Proof.GzwriteApiPutc
import Zlib.Proof.GzwriteApiCloseW
import Zlib.Proof.GzwriteApiVprintf
import Zlib.Proof.GzwriteApiWrite3

/-! # Round-2 bundle (`Zlib.Proof.GzwriteApiTop2`)

`frozenGzwriteSpecsR2`: `FrozenGzwriteSpecs` with `gzflush` and `gzwrite` closed (`gzwaFlushSpecC`,
`gzwaWriteSpecC`), `gzfwrite`, `gzsetparams`, `gzputc` reduced to their narrowed continuations, and the remaining
internal fields / `gzputs` body / `gzprintf_safe` as named hypotheses.  See the hand-off at the top of
`GzwriteApiTop.lean` and `GzwriteWrW3.lean` (exact `hW3` clause). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr

theorem gzwaWriteSpecs_err {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0)) :
    (gzwaWriteSpecs h userExt Wc).toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract := by
  have h1 : gzwaWriteSpecs h userExt Wc "gz_error" = some (gz_errorCoreSpec h userExt).spec := by
    dsimp only [gzwaWriteSpecs]
    rw [SpecEnv.insert_ne _ _ (by rw [Wc.sym_eq]; decide)]
    exact (gz_errorCoreSpec h userExt).insert_lookup _
  simp [SpecEnv.toContracts, h1]

theorem gzwa_extraFwrite_mono {m_clean m : Mem} {os : OSState} {bs : List BlockId} (file : Val) (own : BlockSet)
    (args : List Val) (hslot : StackSlotExt bs m_clean m) (hx : GzwaExtraFwrite file own m_clean os args) :
    GzwaExtraFwrite file own m os args := by
  obtain ⟨b, s1, n1, ha, hd, hr⟩ := hx
  refine ⟨b, s1, n1, ha, hd, ?_⟩
  rcases hr with h1 | h1 | h1 | ⟨bb, off, blk, rfl, hb, hin, hby⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr ⟨bb, off, blk, rfl, hslot.blocks_eq_of_some hb, hin, hby⟩))

/-- `gzputc`'s body spec from `gzwa_putc_vc` over a given environment. -/
noncomputable def gzwaPutcSpecOf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HRpc : GzwaPutcRestHyp prog gEnv m0 os0 specs.toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputc
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  gzwaSpecOfVC specs gzwriteTU_fn_gzputc gzwaPutcCfg h.prog_fns_gzputc
    (fun q hq => by simp only [gzwriteTU_fn_gzputc, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl)
    rfl (fun _ _ _ _ hx => hx) (gzwa_putc_vc h userExt _ HRpc)

noncomputable def frozenGzwriteSpecsR2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0))
    (Z : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (FrozenGzZeroPost prog gEnv m0 os0))
    (CF : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0))
    (hW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePre prog gEnv m0 os0) (FrozenGzWritePost prog gEnv m0 os0))
    (hV : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0))
    (hVP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzvprintf
      (GzVprintfPre prog gEnv m0 os0) (FrozenGzVprintfPost prog gEnv m0 os0))
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (HWr : GzwaWriteRestHyp prog gEnv m0 os0) (HZr : GzwaZeroRestHyp prog gEnv m0 os0)
    (hW10 : GzwaZlibInvGap prog gEnv m0 os0)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0))
    (HIfw : GzwaFwriteIfHyp prog gEnv m0 os0 (gzwaWriteSpecs h userExt Wc).toContracts)
    (Bputs : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputs
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPuts) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bsetp : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzsetparams
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bputc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputc
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsB h userExt I Z CF hW hV hVP hCW hW10
    (gzwaFlushSpecC h userExt Zc Cc HZr)
    Bputc
    Bsetp
    (gzwaWriteSpecC h userExt HWr Wc)
    (gzwaSpecOfVC (gzwaWriteSpecs h userExt Wc) gzwriteTU_fn_gzfwrite {} h.prog_fns_gzfwrite
      (fun q hq => by simp only [gzwriteTU_fn_gzfwrite, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl)
      rfl (fun file own args hslot hx => gzwa_extraFwrite_mono file own args hslot hx)
      (gzwa_fwrite_vc h userExt _ (gzwaWriteSpecs_err h userExt Wc) (gzwa_fwrite_tail HIfw)))
    Bputs hgzprintf

end Zlib.Proof.GzwriteApi
