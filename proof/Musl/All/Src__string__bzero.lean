import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `bzero.c` (`Musl.All.Src__string__bzero`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__bzero

core_tu tu r###"{"tuId":"bzero.c","cFile":"bzero.c","includes":["<string.h>","<strings.h>"],"tags":[],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"bzero"],"retTy":["void"],"params":[["s",["ptr",["void"]]],["n",["int","u64"]]],"variadic":false,"locals":[["__t0",["ptr",["void"]],false]],"body":["call","__t0",["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["var","s",["ptr",["void"]]],["intLit","i32","0"],["var","n",["int","u64"]]]]}]}"###

end Musl.All.Src__string__bzero
