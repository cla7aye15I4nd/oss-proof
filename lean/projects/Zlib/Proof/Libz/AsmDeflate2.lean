import Zlib.Proof.Libz.AsmCore
import Zlib.Proof.Deflate.Api.Set.Dict24

/-!
# `Zlib.Proof.LibzAsmDeflate2` — ledger: `deflateSetDictionary` closed from `h`

`deflateSetDictionary_safe h` has no hypothesis beyond `InitLibzAllProps`: the former premise `SDNegWrap`
(a negative `wrap` comes with `status = FINISH_STATE`) is the fourth conjunct of the `wrap` clause of
`DeflateStateInvCore` (`sdNegWrap_holds`).
-/

namespace Zlib.Proof.LibzAsm

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof

section Ledger

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)

local notation "CS" => Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
  (ZlibInv prog gEnv m0 os0) userWrite

/-! ## deflate.c (14 of 16 closed with `LibzAsmDeflate`) -/

example : CS Zlib.Deflate.deflateSetDictionary_contract := DeflateApi.deflateSetDictionary_safe h

end Ledger

end Zlib.Proof.LibzAsm
