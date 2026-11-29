import Zlib.Proof.LibzAsmCore
import Zlib.Proof.GzreadApiProducer

/-!
# `Zlib.Proof.LibzAsmGz3` — ledger: `gzread`, `gzfread`, `gzgetc`, `gzgetc_`, `gzdirect` (gzread.c)

`gzfread`, `gzgetc`, `gzgetc_`, `gzdirect` are closed with only the initial-state assumption; `gzread` needs in
addition the readability of `errno` at the `zstrerror()` of its tail (`GzraErrnoReadable`, R16).
`libz_safety_of_rest2`: `Goal.libz_safety` from that hypothesis and the deflate / gzwrite producers.
-/

namespace Zlib.Proof.LibzAsm

open C99 C99.Sem Zlib.Spec Zlib.Proof Zlib.Proof.LibzSafety

section Ledger

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)

local notation "CS" => Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
  (ZlibInv prog gEnv m0 os0) userWrite

example : CS Zlib.Gzread.gzfread_contract := GzreadApi.gzra_gzfread_safe0 h
example : CS Zlib.Gzread.gzgetc_contract := GzreadApi.gzra_gzgetc_safe0 h
example : CS Zlib.Gzread.gzgetc__contract := GzreadApi.gzra_gzgetc__safe0 h
example : CS Zlib.Gzread.gzdirect_contract := GzreadApi.gzra_gzdirect_safe0 h
example (hEr : GzreadApi.GzraErrnoReadable prog gEnv m0 os0) : CS Zlib.Gzread.gzread_contract :=
  GzreadApi.gzra_gzread_safe0 h hEr

end Ledger

/-- `Goal.libz_safety` from the `errno` readability (R16) and the deflate and gzwrite producers. -/
theorem libz_safety_of_rest2
    (hEr : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → GzreadApi.GzraErrnoReadable prog gEnv m0 os0)
    (mkDeflate : BundleProducer FrozenDeflateExportSpecs)
    (mkGzwrite : BundleProducer FrozenGzwriteSpecs) :
    Zlib.Spec.Goal.libz_safety :=
  libz_safety_of_rest mkDeflate (GzreadApi.gzreadBundleProducer_of hEr) mkGzwrite

end Zlib.Proof.LibzAsm
