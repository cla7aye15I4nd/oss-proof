import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `psa_crypto_client.c` (`Mbedtls.All.Tf_psa_crypto__core__psa_crypto_client`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Mbedtls.All.Tf_psa_crypto__core__psa_crypto_client

core_tu tu r###"{"tuId":"psa_crypto_client.c","cFile":"psa_crypto_client.c","includes":["\"tf_psa_crypto_common.h\"","\"psa/crypto.h\"","<string.h>","\"mbedtls/platform.h\""],"tags":[{"tag":"psa_key_attributes_s","isUnion":false,"size":24,"align":4,"fields":[["type",0,["int","u16"],null],["bits",2,["int","u16"],null],["lifetime",4,["int","u32"],null],["policy",8,["struct","psa_key_policy_s"],null],["id",20,["int","u32"],null]]},{"tag":"psa_key_policy_s","isUnion":false,"size":12,"align":4,"fields":[["usage",0,["int","u32"],null],["alg",4,["int","u32"],null],["alg2",8,["int","u32"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"psa_reset_key_attributes"],"retTy":["void"],"params":[["attributes",["ptr",["struct","psa_key_attributes_s"]]]],"variadic":false,"locals":[["__t0",["ptr",["void"]],false]],"body":["call","__t0",["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["var","attributes",["ptr",["struct","psa_key_attributes_s"]]]],["intLit","i32","0"],["intLit","u64","24"]]]}]}"###

end Mbedtls.All.Tf_psa_crypto__core__psa_crypto_client
