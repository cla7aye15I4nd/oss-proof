import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strcpy.c` (`Musl.All.Src__string__strcpy`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strcpy

core_tu tu r###"{"tuId":"strcpy.c","cFile":"strcpy.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"__stpcpy"],["ptr",["int","i8"]],[["ptr",["int","i8"]],["ptr",["const",["int","i8"]]]],false]],"constAsserts":[],"fns":[{"sym":[null,"strcpy"],"retTy":["ptr",["int","i8"]],"params":[["dest",["ptr",["int","i8"]]],["src",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["__t0",["ptr",["int","i8"]],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"__stpcpy"],["ptr",["int","i8"]],[["ptr",["int","i8"]],["ptr",["const",["int","i8"]]]],false],[["var","dest",["ptr",["int","i8"]]],["var","src",["ptr",["const",["int","i8"]]]]]],["return",["var","dest",["ptr",["int","i8"]]]]]}]}"###

end Musl.All.Src__string__strcpy
