import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strcat.c` (`Musl.All.Src__string__strcat`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strcat

core_tu tu r###"{"tuId":"strcat.c","cFile":"strcat.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"strcpy"],["ptr",["int","i8"]],[["ptr",["int","i8"]],["ptr",["const",["int","i8"]]]],false],[[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false]],"constAsserts":[],"fns":[{"sym":[null,"strcat"],"retTy":["ptr",["int","i8"]],"params":[["dest",["ptr",["int","i8"]]],["src",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["__t0",["int","u64"],false],["__t1",["ptr",["int","i8"]],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false],[["var","dest",["ptr",["int","i8"]]]]],["call","__t1",["addrOfFn",[null,"strcpy"],["ptr",["int","i8"]],[["ptr",["int","i8"]],["ptr",["const",["int","i8"]]]],false],[["ptrAdd",["var","dest",["ptr",["int","i8"]]],["int","i8"],["var","__t0",["int","u64"]]],["var","src",["ptr",["const",["int","i8"]]]]]]],["return",["var","dest",["ptr",["int","i8"]]]]]}]}"###

end Musl.All.Src__string__strcat
