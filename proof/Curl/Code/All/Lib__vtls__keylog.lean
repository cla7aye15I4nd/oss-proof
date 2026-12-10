import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `keylog.c` (`Curl.Code.All.Lib__vtls__keylog`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Lib__vtls__keylog

core_tu tu r###"{"tuId":"keylog.c","cFile":"keylog.c","includes":["\"curl_setup.h\"","\"vtls/keylog.h\""],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"Curl_tls_keylog_enabled"],"retTy":["bool"],"params":[],"variadic":false,"locals":[],"body":["return",["cast",["bool"],["intLit","i32","0"]]]},{"sym":[null,"Curl_tls_keylog_file_name"],"retTy":["ptr",["const",["int","i8"]]],"params":[],"variadic":false,"locals":[],"body":["return",["nullPtr",["const",["int","i8"]]]]}]}"###

end Curl.Code.All.Lib__vtls__keylog
