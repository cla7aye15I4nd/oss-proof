import Zlib.Proof.GzwriteApiInv2

/-! # The `FrozenGzwriteSpecs` bundle from body specs (`Zlib.Proof.GzwriteApiBundle`)

`frozenGzwriteSpecsB`: `FrozenGzwriteSpecs` from the lower layer (`I`, `Z`, `CF`), the internal fields (`hW`,
`hV`, `hVP`, `hCW`), W10's apartness (`hW10`), the six public body specs (`GzwaPre` / `GzwaPost`) and
`gzprintf_safe`.  `gzclose_w_safe` is derived from `hCW` (`gzwa_gzclose_w_safe`), the six others from their body
specs through `gzwa_safe_of_body` and `gzwa_invStep`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof

def frozenGzwriteSpecsB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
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
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (Bflush : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzflush
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bputc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputc
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bsetp : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzsetparams
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bwrite : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzwrite
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraWrite) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (Bfwrite : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzfwrite
      (GzwaPre prog gEnv m0 os0 3 GzwaExtraFwrite) (GzwaPost prog gEnv m0 os0 3 GzwaRetU64))
    (Bputs : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputs
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPuts) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  GzwriteWr.frozenGzwriteSpecs h userExt I Z CF hW hV hVP hCW
    (gzwa_gzwrite_safe h (gzwa_invStep hW10) Bwrite)
    (gzwa_gzfwrite_safe h (gzwa_invStep hW10) Bfwrite)
    (gzwa_gzputc_safe h (gzwa_invStep hW10) Bputc)
    (gzwa_gzputs_safe h (gzwa_invStep hW10) Bputs)
    hgzprintf
    (gzwa_gzflush_safe h (gzwa_invStep hW10) Bflush)
    (gzwa_gzsetparams_safe h (gzwa_invStep hW10) Bsetp)
    (gzwa_gzclose_w_safe h hCW)

end Zlib.Proof.GzwriteApi
