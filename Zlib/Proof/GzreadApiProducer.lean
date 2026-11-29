import Zlib.Proof.GzreadApiBundle
import Zlib.Proof.GzreadPubClosed
import Zlib.Proof.LibzSafety

/-! # The `FrozenGzreadSpecs` producer (`Zlib.Proof.GzreadApiProducer`)

Every field of `FrozenGzreadSpecs` from `h` alone, except `gzread_safe`, which needs the readability of `errno`
at the `zstrerror()` call of `gzread`'s tail (`GzraErrnoReadable`, R16; to come from `ZlibInv`, spec pass phase 3). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof Zlib.Spec Zlib.Proof

/-- `BundleProducer FrozenGzreadSpecs` from the `errno` readability (R16). -/
noncomputable def gzreadBundleProducer_of
    (hEr : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → GzraErrnoReadable prog gEnv m0 os0) :
    Zlib.Proof.LibzSafety.BundleProducer FrozenGzreadSpecs :=
  fun _ _ _ _ h userExt userWrite =>
    frozenGzreadSpecs h userWrite userExt (Zlib.Proof.InflateMain.frozenInflateExportSpecs h userWrite userExt)
      (Zlib.Proof.GzreadPub.gzrpCloseRSpec0 h userExt) (hEr _ _ _ _ h)
      (Zlib.Proof.GzreadPub.gzrp_gzungetc_safe0 h) (Zlib.Proof.GzreadPub.gzrp_gzgets_safe0 h)
      (Zlib.Proof.GzreadPub.gzrp_gzclose_r_safe0 h)

end Zlib.Proof.GzreadApi
