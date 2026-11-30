import Zlib.Proof.Libz.AsmCore
import Zlib.Proof.Gzlib.Basic
import Zlib.Proof.Gzread.Pub.Ungetc.S3
import Zlib.Proof.Gzread.Pub.Close.RC

/-!
# `Zlib.Proof.LibzAsmGz` — ledger: gzlib.c (14/14) and the two gzread.c contracts closed via inflate

`gzungetc` and `gzclose_r` only need the inflate bundle, now closed; the other six gzread.c
contracts, all eight gzwrite.c contracts and `gzclose` still wait for their bundles.
-/

namespace Zlib.Proof.LibzAsm

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof

/-- `gzungetc`, closed: the inflate bundle plugged into `gzrp_gzungetc_safe5`. -/
theorem gzungetc_safe_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzungetc_contract :=
  GzreadPub.gzrp_gzungetc_safe5 h (inflateBundleProducer prog gEnv m0 os0 h userExt userWrite)

/-- `gzclose_r`, closed: the inflate bundle plugged into `gzrp_gzclose_r_safe_full`. -/
theorem gzclose_r_safe_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzclose_r_contract :=
  GzreadPub.gzrp_gzclose_r_safe_full h userExt (inflateBundleProducer prog gEnv m0 os0 h userExt userWrite)

section Ledger

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)

local notation "CS" => Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
  (ZlibInv prog gEnv m0 os0) userWrite

/-! ## gzlib.c (14 of 14 closed) -/

example : CS Zlib.Gzlib.gzopen_contract := gzopen_safe h
example : CS Zlib.Gzlib.gzopen64_contract := gzopen64_safe h
example : CS Zlib.Gzlib.gzdopen_contract := gzdopen_safe h
example : CS Zlib.Gzlib.gzbuffer_contract := gzbuffer_safe h
example : CS Zlib.Gzlib.gzrewind_contract := gzrewind_safe h
example : CS Zlib.Gzlib.gzseek64_contract := gzseek64_safe h
example : CS Zlib.Gzlib.gzseek_contract := gzseek_safe h
example : CS Zlib.Gzlib.gztell64_contract := gztell64_safe h
example : CS Zlib.Gzlib.gztell_contract := gztell_safe h
example : CS Zlib.Gzlib.gzoffset64_contract := gzoffset64_safe h
example : CS Zlib.Gzlib.gzoffset_contract := gzoffset_safe h
example : CS Zlib.Gzlib.gzeof_contract := gzeof_safe h
example : CS Zlib.Gzlib.gzerror_contract := gzerror_safe h
example : CS Zlib.Gzlib.gzclearerr_contract := gzclearerr_safe h

/-! ## gzread.c (2 of 8 closed) -/

example : CS Zlib.Gzread.gzungetc_contract := gzungetc_safe_closed h
example : CS Zlib.Gzread.gzclose_r_contract := gzclose_r_safe_closed h

end Ledger

end Zlib.Proof.LibzAsm
