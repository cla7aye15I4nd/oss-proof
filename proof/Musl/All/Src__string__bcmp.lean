import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `bcmp.c` (`Musl.All.Src__string__bcmp`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__bcmp

core_tu tu r###"{"tuId":"bcmp.c","cFile":"bcmp.c","includes":["<string.h>","<strings.h>"],"tags":[],"globals":[],"extProtos":[[[null,"memcmp"],["int","i32"],[["ptr",["const",["void"]]],["ptr",["const",["void"]]],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"bcmp"],"retTy":["int","i32"],"params":[["s1",["ptr",["const",["void"]]]],["s2",["ptr",["const",["void"]]]],["n",["int","u64"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"memcmp"],["int","i32"],[["ptr",["const",["void"]]],["ptr",["const",["void"]]],["int","u64"]],false],[["var","s1",["ptr",["const",["void"]]]],["var","s2",["ptr",["const",["void"]]]],["var","n",["int","u64"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__string__bcmp
