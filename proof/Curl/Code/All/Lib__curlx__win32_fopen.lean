import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `win32-fopen.c` (`Curl.Code.All.Lib__curlx__win32_fopen`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Lib__curlx__win32_fopen

core_tu tu r###"{"tuId":"win32-fopen.c","cFile":"win32-fopen.c","includes":["\"curl_setup.h\"","\"curlx/win32-fopen.h\""],"tags":[],"globals":[],"extProtos":[[[null,"fseeko"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["int","i64"],["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"curlx_fseek"],"retTy":["int","i32"],"params":[["stream",["ptr",["void"]]],["offset",["int","i64"]],["whence",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"fseeko"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["int","i64"],["int","i32"]],false],[["cast",["ptr",["struct","_IO_FILE"]],["var","stream",["ptr",["void"]]]],["var","offset",["int","i64"]],["var","whence",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Curl.Code.All.Lib__curlx__win32_fopen
