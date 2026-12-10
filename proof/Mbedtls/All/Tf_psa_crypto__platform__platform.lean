import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `platform.c` (`Mbedtls.All.Tf_psa_crypto__platform__platform`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Mbedtls.All.Tf_psa_crypto__platform__platform

core_tu tu r###"{"tuId":"platform.c","cFile":"platform.c","includes":["\"tf_psa_crypto_common.h\"","\"mbedtls/platform.h\"","\"mbedtls/platform_util.h\"","\"mbedtls/private/error_common.h\""],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"mbedtls_platform_setup"],"retTy":["int","i32"],"params":[["ctx",["ptr",["struct","mbedtls_platform_context"]]]],"variadic":false,"locals":[["__t0",["ptr",["struct","mbedtls_platform_context"]],false]],"body":["seq",["setLocal","__t0",["var","ctx",["ptr",["struct","mbedtls_platform_context"]]]],["return",["intLit","i32","0"]]]},{"sym":[null,"mbedtls_platform_teardown"],"retTy":["void"],"params":[["ctx",["ptr",["struct","mbedtls_platform_context"]]]],"variadic":false,"locals":[["__t0",["ptr",["struct","mbedtls_platform_context"]],false]],"body":["setLocal","__t0",["var","ctx",["ptr",["struct","mbedtls_platform_context"]]]]}]}"###

end Mbedtls.All.Tf_psa_crypto__platform__platform
