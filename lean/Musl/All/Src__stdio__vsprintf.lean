import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `vsprintf.c` (`Musl.All.Src__stdio__vsprintf`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdio__vsprintf

core_tu tu r###"{"tuId":"vsprintf.c","cFile":"vsprintf.c","includes":["<stdio.h>","<limits.h>"],"tags":[],"globals":[],"extProtos":[[[null,"vsnprintf"],["int","i32"],[["ptr",["int","i8"]],["int","u64"],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"vsprintf"],"retTy":["int","i32"],"params":[["s",["ptr",["int","i8"]]],["fmt",["ptr",["const",["int","i8"]]]],["ap",["ptr",["struct","__va_list_tag"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"vsnprintf"],["int","i32"],[["ptr",["int","i8"]],["int","u64"],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false],[["var","s",["ptr",["int","i8"]]],["cast",["int","u64"],["binary","add",["cast",["int","u32"],["intLit","i32","2147483647"]],["intLit","u32","1"],["int","u32"]]],["var","fmt",["ptr",["const",["int","i8"]]]],["var","ap",["ptr",["struct","__va_list_tag"]]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__stdio__vsprintf
