import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `http2.c` (`Curl.Code.All.Lib__http2`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Lib__http2

core_tu tu r###"{"tuId":"http2.c","cFile":"http2.c","includes":["\"curl_setup.h\""],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"curl_pushheader_bynum"],"retTy":["ptr",["int","i8"]],"params":[["h",["ptr",["struct","curl_pushheaders"]]],["num",["int","u64"]]],"variadic":false,"locals":[["__t0",["ptr",["struct","curl_pushheaders"]],false],["__t1",["int","u64"],false]],"body":["seq",["setLocal","__t0",["var","h",["ptr",["struct","curl_pushheaders"]]]],["seq",["setLocal","__t1",["var","num",["int","u64"]]],["return",["nullPtr",["int","i8"]]]]]},{"sym":[null,"curl_pushheader_byname"],"retTy":["ptr",["int","i8"]],"params":[["h",["ptr",["struct","curl_pushheaders"]]],["name",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["__t0",["ptr",["struct","curl_pushheaders"]],false],["__t1",["ptr",["const",["int","i8"]]],false]],"body":["seq",["setLocal","__t0",["var","h",["ptr",["struct","curl_pushheaders"]]]],["seq",["setLocal","__t1",["var","name",["ptr",["const",["int","i8"]]]]],["return",["nullPtr",["int","i8"]]]]]}]}"###

end Curl.Code.All.Lib__http2
