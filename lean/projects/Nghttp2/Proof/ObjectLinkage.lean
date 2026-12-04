import Nghttp2

namespace Nghttp2.Proof

open C99 Machine C99.Sem Nghttp2.Lib.Helper Nghttp2.Lib.Http

/-- At ASCII `@`, the public helper's authority table contains 1 and the HTTP parser's
private table contains 0. Check the stored bytes and execute both functions on that input. -/
private def authorityTables (files : List TU) : Option Bool := do
  let base := fun i => UInt64.ofNat ((i + 1) * 4096)
  let (p, env, m, os) ← initProg files base base base 4096
  let (helper, _) ← (p.fnStatics "nghttp2_check_authority" ++ env).lookup "VALID_AUTHORITY_CHARS"
  let (http, _) ← (p.fnStatics "check_authority" ++ env).lookup "VALID_AUTHORITY_CHARS"
  let off := Int64.ofNat '@'.toNat
  let helperEntry ← m.readBytes helper off 1
  let httpEntry ← m.readBytes http off 1
  let (buf, m) ← allocChecked m 1 1 .rw .stack 0x100000 (fun _ => .byte 64)
  let args := [(Val.ptr buf 0, CTy.ptr (.const_ (.int .u8))), (.int .u64 1, .int .u64)]
  let check (name : String) := do
    let entry ← C99.DSL.Smoke.callFunction p env m os name args
    C99.DSL.Smoke.execSteps p entry 250
  let publicResult ← check "nghttp2_check_authority"
  let httpResult ← check "check_authority"
  return helper != http && helperEntry == [.byte 1] && httpEntry == [.byte 0] &&
    publicResult == .int .i32 1 && httpResult == .int .i32 0

#guard authorityTables Nghttp2.contractedFiles == some true
#guard authorityTables [helperTU, httpTU] == some true
#guard authorityTables [httpTU, helperTU] == some true

end Nghttp2.Proof
