import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `vprintf.c` (`Musl.All.Src__stdio__vprintf`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdio__vprintf

core_tu tu r###"{"tuId":"vprintf.c","cFile":"vprintf.c","includes":["<stdio.h>"],"tags":[],"globals":[],"extProtos":[[[null,"vfprintf"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"vprintf"],"retTy":["int","i32"],"params":[["fmt",["ptr",["const",["int","i8"]]]],["ap",["ptr",["struct","__va_list_tag"]]]],"variadic":false,"locals":[["__t0",["ptr",["struct","_IO_FILE"]],false],["__t1",["int","i32"],false]],"body":["seq",["load","__t0",["addrOfGlobal",[null,"stdout"],["const",["ptr",["struct","_IO_FILE"]]]],["const",["ptr",["struct","_IO_FILE"]]]],["seq",["call","__t1",["addrOfFn",[null,"vfprintf"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false],[["var","__t0",["const",["ptr",["struct","_IO_FILE"]]]],["var","fmt",["ptr",["const",["int","i8"]]]],["var","ap",["ptr",["struct","__va_list_tag"]]]]],["return",["var","__t1",["int","i32"]]]]]}]}"###

end Musl.All.Src__stdio__vprintf
