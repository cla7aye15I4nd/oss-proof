import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `rindex.c` (`Musl.All.Src__string__rindex`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__rindex

core_tu tu r###"{"tuId":"rindex.c","cFile":"rindex.c","includes":["<string.h>","<strings.h>"],"tags":[],"globals":[],"extProtos":[[[null,"strrchr"],["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]],["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"rindex"],"retTy":["ptr",["int","i8"]],"params":[["s",["ptr",["const",["int","i8"]]]],["c",["int","i32"]]],"variadic":false,"locals":[["__t0",["ptr",["int","i8"]],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"strrchr"],["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]],["int","i32"]],false],[["var","s",["ptr",["const",["int","i8"]]]],["var","c",["int","i32"]]]],["return",["var","__t0",["ptr",["int","i8"]]]]]}]}"###

end Musl.All.Src__string__rindex
