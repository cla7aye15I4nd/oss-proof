import Zlib.Proof.Libz.AsmCore
import Zlib.Proof.Gzread.Api.Producer

/-!
# `Zlib.Proof.LibzAsmGz3` — ledger: `gzread`, `gzfread`, `gzgetc`, `gzgetc_`, `gzdirect` (gzread.c)

All five are closed with only the initial-state assumption (`gzread`'s `zstrerror()` reads `errno`, readable by
the `ErrnoReadable` conjunct of `ZlibInv`).
`libz_safety_of_rest2`: `Goal.libz_safety` from the deflate and gzwrite producers.
-/

namespace Zlib.Proof.LibzAsm

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof Zlib.Proof.LibzSafety

section Ledger

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)

local notation "CS" => Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
  (ZlibInv prog gEnv m0 os0) userWrite

example : CS Zlib.Gzread.gzfread_contract := GzreadApi.gzra_gzfread_safe0 h
example : CS Zlib.Gzread.gzgetc_contract := GzreadApi.gzra_gzgetc_safe0 h
example : CS Zlib.Gzread.gzgetc__contract := GzreadApi.gzra_gzgetc__safe0 h
example : CS Zlib.Gzread.gzdirect_contract := GzreadApi.gzra_gzdirect_safe0 h
example : CS Zlib.Gzread.gzread_contract := GzreadApi.gzra_gzread_safe0 h

end Ledger

/-- `Goal.libz_safety` from the deflate and gzwrite producers. -/
theorem libz_safety_of_rest2
    (mkDeflate : BundleProducer FrozenDeflateExportSpecs)
    (mkGzwrite : BundleProducer FrozenGzwriteSpecs) :
    Zlib.Spec.Goal.libz_safety :=
  libz_safety_of_rest mkDeflate GzreadApi.gzreadBundleProducer mkGzwrite

end Zlib.Proof.LibzAsm
