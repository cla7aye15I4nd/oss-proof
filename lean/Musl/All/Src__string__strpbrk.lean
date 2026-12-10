import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strpbrk.c` (`Musl.All.Src__string__strpbrk`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strpbrk

core_tu tu r###"{"tuId":"strpbrk.c","cFile":"strpbrk.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"strcspn"],["int","u64"],[["ptr",["const",["int","i8"]]],["ptr",["const",["int","i8"]]]],false]],"constAsserts":[],"fns":[{"sym":[null,"strpbrk"],"retTy":["ptr",["int","i8"]],"params":[["s",["ptr",["const",["int","i8"]]]],["b",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["__t0",["int","u64"],false],["__t1",["ptr",["const",["int","i8"]]],false],["__t2",["int","i8"],false],["__t3",["ptr",["int","i8"]],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"strcspn"],["int","u64"],[["ptr",["const",["int","i8"]]],["ptr",["const",["int","i8"]]]],false],[["var","s",["ptr",["const",["int","i8"]]]],["var","b",["ptr",["const",["int","i8"]]]]]],["seq",["setLocal","s",["ptrAdd",["var","s",["ptr",["const",["int","i8"]]]],["const",["int","i8"]],["var","__t0",["int","u64"]]]],["setLocal","__t1",["var","s",["ptr",["const",["int","i8"]]]]]]],["seq",["load","__t2",["var","s",["ptr",["const",["int","i8"]]]],["const",["int","i8"]]],["seq",["ifElse",["cast",["int","i32"],["var","__t2",["const",["int","i8"]]]],["setLocal","__t3",["var","s",["ptr",["const",["int","i8"]]]]],["setLocal","__t3",["nullPtr",["int","i8"]]]],["return",["var","__t3",["ptr",["int","i8"]]]]]]]}]}"###

end Musl.All.Src__string__strpbrk
