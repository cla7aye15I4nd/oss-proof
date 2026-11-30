import Zlib.Proof.Libz.AsmGz3
import Zlib.Proof.Gzwrite.Api.Top8

/-!
# `Zlib.Proof.LibzAsmGz4` — `Goal.libz_safety` from the deflate bundle alone

The gzwrite producer needs, besides closed specs, only the internal `deflate` and `deflateParams` call specs; both
are fields of `FrozenDeflateExportSpecs` (`.deflate`, `.deflateParams`), so the deflate bundle producer is the
only remaining input.
-/

namespace Zlib.Proof.LibzAsm

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof Zlib.Proof.LibzSafety

/-- **`Goal.libz_safety` from the deflate bundle producer.** -/
theorem libz_safety_of_deflate (mkDeflate : BundleProducer FrozenDeflateExportSpecs) :
    Zlib.Spec.Goal.libz_safety :=
  libz_safety_of_rest2 mkDeflate
    (GzwriteApi.gzwriteBundleProducer_of
      (fun prog gEnv m0 os0 h userExt => (mkDeflate prog gEnv m0 os0 h userExt (fun _ => False)).deflate)
      (fun prog gEnv m0 os0 h userExt => (mkDeflate prog gEnv m0 os0 h userExt (fun _ => False)).deflateParams))

end Zlib.Proof.LibzAsm
