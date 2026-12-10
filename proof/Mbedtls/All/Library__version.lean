import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `version.c` (`Mbedtls.All.Library__version`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Mbedtls.All.Library__version

core_tu tu r###"{"tuId":"version.c","cFile":"version.c","includes":["\"ssl_misc.h\"","\"mbedtls/version.h\"","<string.h>"],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"mbedtls_version_get_number"],"retTy":["int","u32"],"params":[],"variadic":false,"locals":[],"body":["return",["cast",["int","u32"],["intLit","i32","67305472"]]]},{"sym":[null,"mbedtls_version_get_string"],"retTy":["ptr",["const",["int","i8"]]],"params":[],"variadic":false,"locals":[],"body":["return",["strLit",[52,46,51,46,48]]]},{"sym":[null,"mbedtls_version_get_string_full"],"retTy":["ptr",["const",["int","i8"]]],"params":[],"variadic":false,"locals":[],"body":["return",["strLit",[77,98,101,100,32,84,76,83,32,52,46,51,46,48]]]}]}"###

end Mbedtls.All.Library__version
