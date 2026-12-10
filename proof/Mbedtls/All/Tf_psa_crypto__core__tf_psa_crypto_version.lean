import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `tf_psa_crypto_version.c` (`Mbedtls.All.Tf_psa_crypto__core__tf_psa_crypto_version`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Mbedtls.All.Tf_psa_crypto__core__tf_psa_crypto_version

core_tu tu r###"{"tuId":"tf_psa_crypto_version.c","cFile":"tf_psa_crypto_version.c","includes":["\"tf_psa_crypto_common.h\"","\"tf-psa-crypto/version.h\""],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"tf_psa_crypto_version_get_number"],"retTy":["int","u32"],"params":[],"variadic":false,"locals":[],"body":["return",["cast",["int","u32"],["intLit","i32","16973824"]]]},{"sym":[null,"tf_psa_crypto_version_get_string"],"retTy":["ptr",["const",["int","i8"]]],"params":[],"variadic":false,"locals":[],"body":["return",["strLit",[49,46,51,46,48]]]},{"sym":[null,"tf_psa_crypto_version_get_string_full"],"retTy":["ptr",["const",["int","i8"]]],"params":[],"variadic":false,"locals":[],"body":["return",["strLit",[84,70,45,80,83,65,45,67,114,121,112,116,111,32,49,46,51,46,48]]]}]}"###

end Mbedtls.All.Tf_psa_crypto__core__tf_psa_crypto_version
