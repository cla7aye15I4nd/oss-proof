import Nghttp2.Code.lib.«nghttp2_helper.c»
import Nghttp2.Code.lib.«nghttp2_http.c»

namespace Nghttp2.Proof

open C99 Machine C99.Sem Nghttp2.Lib.Helper Nghttp2.Lib.Http

private def authorityBlocks (files : List TU) : Option (BlockId × BlockId) := do
  let base := fun i => UInt64.ofNat ((i + 1) * 4096)
  let (p, env, _, _) ← initProg files base base base 4096
  let (a, _) ← (p.fnStatics "nghttp2_check_authority" ++ env).lookup "VALID_AUTHORITY_CHARS"
  let (b, _) ← (p.fnStatics "check_authority" ++ env).lookup "VALID_AUTHORITY_CHARS"
  return (a, b)

private def tablesAreSeparate (units : List TU) : Bool :=
  match authorityBlocks units with
  | some (a, b) => a != b
  | none => false

#guard tablesAreSeparate [helperTU, httpTU]
#guard tablesAreSeparate [httpTU, helperTU]

end Nghttp2.Proof
