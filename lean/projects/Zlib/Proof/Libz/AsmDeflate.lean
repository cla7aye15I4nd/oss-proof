import Zlib.Proof.Libz.AsmCore
import Zlib.Proof.Deflate.Init.Top
import Zlib.Proof.Deflate.Init.EndSafe
import Zlib.Proof.Deflate.Reset.SafeTop
import Zlib.Proof.Deflate.Api.Base
import Zlib.Proof.Deflate.Api.GetDict
import Zlib.Proof.Deflate.Api.Set.Header
import Zlib.Proof.Deflate.Api.Pending
import Zlib.Proof.Deflate.Api.Prime.CopyInv
import Zlib.Proof.Deflate.Api.Tune
import Zlib.Proof.Deflate.Api.Bound6
import Zlib.Proof.Deflate.Api.Copy.Copy26

/-!
# `Zlib.Proof.LibzAsmDeflate` — ledger: the 13 deflate.c contracts already closed from `h`

Still pending on the deflate bundle: `deflateSetDictionary`, `deflateParams`, `deflate`
(and through `deflate*`, the four `compress*` contracts).
-/

namespace Zlib.Proof.LibzAsm

open C99 Machine C99.Sem Zlib.Spec Zlib.Proof

section Ledger

variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
  {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)

local notation "CS" => Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
  (ZlibInv prog gEnv m0 os0) userWrite

/-! ## deflate.c (13 of 16 closed) -/

example : CS Zlib.Deflate.deflateInit__contract := deflateInit__safe_closed h
example : CS Zlib.Deflate.deflateInit2__contract := deflateInit2__safe_closed h
example : CS Zlib.Deflate.deflateGetDictionary_contract := DeflateApi.deflateGetDictionary_safe h
example : CS Zlib.Deflate.deflateReset_contract := deflateReset_safe h
example : CS Zlib.Deflate.deflateSetHeader_contract := DeflateApi.deflateSetHeader_safe h
example : CS Zlib.Deflate.deflatePending_contract := DeflateApi.deflatePending_safe h
example : CS Zlib.Deflate.deflateUsed_contract := DeflateApi.deflateUsed_safe h
example : CS Zlib.Deflate.deflatePrime_contract := DeflateApi.deflatePrime_safe h
example : CS Zlib.Deflate.deflateTune_contract := DeflateApi.deflateTune_safe h
example : CS Zlib.Deflate.deflateBound_z_contract := DeflateApi.deflateBound_z_safe h
example : CS Zlib.Deflate.deflateBound_contract := DeflateApi.deflateBound_safe h
example : CS Zlib.Deflate.deflateEnd_contract := deflateEnd_safe h
example : CS Zlib.Deflate.deflateCopy_contract := DeflateApi.deflateCopy_safe h

end Ledger

end Zlib.Proof.LibzAsm
