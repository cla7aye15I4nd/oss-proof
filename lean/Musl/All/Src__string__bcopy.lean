import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `bcopy.c` (`Musl.All.Src__string__bcopy`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__bcopy

core_tu tu r###"{"tuId":"bcopy.c","cFile":"bcopy.c","includes":["<string.h>","<strings.h>"],"tags":[],"globals":[],"extProtos":[[[null,"memmove"],["ptr",["void"]],[["ptr",["void"]],["ptr",["const",["void"]]],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"bcopy"],"retTy":["void"],"params":[["s1",["ptr",["const",["void"]]]],["s2",["ptr",["void"]]],["n",["int","u64"]]],"variadic":false,"locals":[["__t0",["ptr",["void"]],false]],"body":["call","__t0",["addrOfFn",[null,"memmove"],["ptr",["void"]],[["ptr",["void"]],["ptr",["const",["void"]]],["int","u64"]],false],[["var","s2",["ptr",["void"]]],["var","s1",["ptr",["const",["void"]]]],["var","n",["int","u64"]]]]}]}"###

end Musl.All.Src__string__bcopy
