import Zlib.Proof.Gzread.Api.Bundle
import Zlib.Proof.Gzread.Pub.Closed
import Zlib.Proof.Libz.Safety

/-! # The `FrozenGzreadSpecs` producer (`Zlib.Proof.GzreadApiProducer`)

Every field of `FrozenGzreadSpecs` from `h` alone. (`gzread`'s `zstrerror()` reads `errno`, whose readability is
the `ErrnoReadable` conjunct of `ZlibInv` at the entry of `gzread`, carried across the `gz_read` step.) -/

namespace Zlib.Proof.GzreadApi
open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Proof

/-- **`BundleProducer FrozenGzreadSpecs`**, closed. -/
noncomputable def gzreadBundleProducer : Zlib.Proof.LibzSafety.BundleProducer FrozenGzreadSpecs :=
  fun _ _ _ _ h userExt userWrite =>
    frozenGzreadSpecs h userWrite userExt (Zlib.Proof.InflateMain.frozenInflateExportSpecs h userWrite userExt)
      (Zlib.Proof.GzreadPub.gzrpCloseRSpec0 h userExt)
      (Zlib.Proof.GzreadPub.gzrp_gzungetc_safe0 h) (Zlib.Proof.GzreadPub.gzrp_gzgets_safe0 h)
      (Zlib.Proof.GzreadPub.gzrp_gzclose_r_safe0 h)

end Zlib.Proof.GzreadApi
