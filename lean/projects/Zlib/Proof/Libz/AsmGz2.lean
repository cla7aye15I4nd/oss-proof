import Zlib.Proof.Libz.AsmCore
import Zlib.Proof.Gzread.Pub.Closed

/-!
# `Zlib.Proof.LibzAsmGz2` — ledger: `gzgets` (gzread.c), closed with only the initial-state assumption
-/

namespace Zlib.Proof.LibzAsm

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof

section Ledger

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)

local notation "CS" => Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
  (ZlibInv prog gEnv m0 os0) userWrite

example : CS Zlib.Gzread.gzgets_contract := GzreadPub.gzrp_gzgets_safe0 h

end Ledger

end Zlib.Proof.LibzAsm
