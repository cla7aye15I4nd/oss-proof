import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `entropy_poll.c` (`Mbedtls.All.Tf_psa_crypto__drivers__builtin__src__entropy_poll`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Mbedtls.All.Tf_psa_crypto__drivers__builtin__src__entropy_poll

core_tu tu r###"{"tuId":"entropy_poll.c","cFile":"entropy_poll.c","includes":["\"tf_psa_crypto_common.h\"","<string.h>","\"mbedtls/platform.h\"","\"mbedtls/private/entropy.h\"","\"entropy_poll.h\"","\"mbedtls/private/error_common.h\"","<psa/crypto_driver_random.h>"],"tags":[],"globals":[],"extProtos":[[[null,"mbedtls_platform_get_entropy"],["int","i32"],[["int","u32"],["ptr",["int","u64"]],["ptr",["int","u8"]],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"mbedtls_entropy_poll_platform"],"retTy":["int","i32"],"params":[["data",["ptr",["void"]]],["output",["ptr",["int","u8"]]],["len",["int","u64"]],["olen",["ptr",["int","u64"]]]],"variadic":false,"locals":[["ret",["int","i32"],false],["estimate_bits",["int","u64"],true],["__t0",["ptr",["void"]],false],["__t1",["int","u64"],false],["__t2",["int","i32"],false],["__t3",["int","i32"],false],["__t4",["int","u64"],false]],"body":["seq",["store",["addrOfLocal","estimate_bits",["int","u64"]],["int","u64"],["cast",["int","u64"],["intLit","i32","0"]]],["seq",["setLocal","__t0",["var","data",["ptr",["void"]]]],["seq",["seq",["setLocal","__t1",["var","len",["int","u64"]]],["store",["var","olen",["ptr",["int","u64"]]],["int","u64"],["var","__t1",["int","u64"]]]],["seq",["seq",["call","__t2",["addrOfFn",[null,"mbedtls_platform_get_entropy"],["int","i32"],[["int","u32"],["ptr",["int","u64"]],["ptr",["int","u8"]],["int","u64"]],false],[["cast",["int","u32"],["intLit","i32","0"]],["addrOfLocal","estimate_bits",["int","u64"]],["var","output",["ptr",["int","u8"]]],["var","len",["int","u64"]]]],["seq",["setLocal","ret",["var","__t2",["int","i32"]]],["setLocal","__t3",["var","ret",["int","i32"]]]]],["seq",["ifElse",["binary","ne",["var","ret",["int","i32"]],["intLit","i32","0"],["int","i32"]],["return",["var","ret",["int","i32"]]],["skip"]],["seq",["seq",["load","__t4",["addrOfLocal","estimate_bits",["int","u64"]],["int","u64"]],["ifElse",["binary","lt",["var","__t4",["int","u64"]],["binary","mul",["cast",["int","u64"],["intLit","i32","8"]],["var","len",["int","u64"]],["int","u64"]],["int","i32"]],["return",["unary","neg",["intLit","i32","148"],["int","i32"]]],["skip"]]],["return",["intLit","i32","0"]]]]]]]]}]}"###

end Mbedtls.All.Tf_psa_crypto__drivers__builtin__src__entropy_poll
