import Zlib.Proof.Libz.Safety
import Zlib.Proof.Inflate.Main.SafeClosed
import Zlib.Proof.Infback.Bundle

/-!
# `Zlib.Proof.LibzAsmCore` — inflate and infback producers plugged into `libz_safety_of_frozen`

`inflateBundleProducer` / `infbackBundleProducer` are the two closed producers;
`libz_safety_of_rest` is `Goal.libz_safety` from the three remaining producers (deflate, gzread,
gzwrite); the four `uncompress*` contracts are closed from `h` alone.
-/

namespace Zlib.Proof.LibzAsm

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof Zlib.Proof.LibzSafety

/-- The closed `FrozenInflateExportSpecs` producer. -/
noncomputable def inflateBundleProducer : BundleProducer FrozenInflateExportSpecs :=
  fun _ _ _ _ h userExt userWrite => Zlib.Proof.InflateMain.frozenInflateExportSpecs h userWrite userExt

/-- The closed `FrozenInfbackSpecs` producer (re-export). -/
noncomputable abbrev infbackBundleProducer : InfbackBundleProducer :=
  Zlib.Proof.Infback.infbackBundleProducer

/-- `Goal.libz_safety` from the deflate, gzread and gzwrite producers alone. -/
theorem libz_safety_of_rest
    (mkDeflate : BundleProducer FrozenDeflateExportSpecs)
    (mkGzread : BundleProducer FrozenGzreadSpecs)
    (mkGzwrite : BundleProducer FrozenGzwriteSpecs) :
    Zlib.Spec.Goal.libz_safety :=
  libz_safety_of_frozen inflateBundleProducer mkDeflate infbackBundleProducer mkGzread mkGzwrite

section Uncompr

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler}

theorem uncompress2_z_safe_closed (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Uncompr.uncompress2_z_contract :=
  uncompress2_z_safe h (inflateBundleProducer prog gEnv m0 os0 h userExt userWrite)

theorem uncompress2_safe_closed (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Uncompr.uncompress2_contract :=
  uncompress2_safe h (inflateBundleProducer prog gEnv m0 os0 h userExt userWrite)

theorem uncompress_z_safe_closed (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Uncompr.uncompress_z_contract :=
  uncompress_z_safe h (inflateBundleProducer prog gEnv m0 os0 h userExt userWrite)

theorem uncompress_safe_closed (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Uncompr.uncompress_contract :=
  uncompress_safe h (inflateBundleProducer prog gEnv m0 os0 h userExt userWrite)

end Uncompr

end Zlib.Proof.LibzAsm
