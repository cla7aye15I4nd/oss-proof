import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strncpy.c` (`Musl.All.Src__string__strncpy`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strncpy

core_tu tu r###"{"tuId":"strncpy.c","cFile":"strncpy.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"__stpncpy"],["ptr",["int","i8"]],[["ptr",["int","i8"]],["ptr",["const",["int","i8"]]],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"strncpy"],"retTy":["ptr",["int","i8"]],"params":[["d",["ptr",["int","i8"]]],["s",["ptr",["const",["int","i8"]]]],["n",["int","u64"]]],"variadic":false,"locals":[["__t0",["ptr",["int","i8"]],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"__stpncpy"],["ptr",["int","i8"]],[["ptr",["int","i8"]],["ptr",["const",["int","i8"]]],["int","u64"]],false],[["var","d",["ptr",["int","i8"]]],["var","s",["ptr",["const",["int","i8"]]]],["var","n",["int","u64"]]]],["return",["var","d",["ptr",["int","i8"]]]]]}]}"###

end Musl.All.Src__string__strncpy
