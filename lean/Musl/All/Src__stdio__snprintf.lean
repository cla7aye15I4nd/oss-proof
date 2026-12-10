import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `snprintf.c` (`Musl.All.Src__stdio__snprintf`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdio__snprintf

core_tu tu r###"{"tuId":"snprintf.c","cFile":"snprintf.c","includes":["<stdio.h>","<stdarg.h>"],"tags":[],"globals":[],"extProtos":[[[null,"__builtin_va_end"],["void"],[["ptr",["struct","__va_list_tag"]]],false],[[null,"__builtin_va_start"],["void"],[["ptr",["struct","__va_list_tag"]]],true],[[null,"vsnprintf"],["int","i32"],[["ptr",["int","i8"]],["int","u64"],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"snprintf"],"retTy":["int","i32"],"params":[["s",["ptr",["int","i8"]]],["n",["int","u64"]],["fmt",["ptr",["const",["int","i8"]]]]],"variadic":true,"locals":[["ret",["int","i32"],false],["ap",["array",["struct","__va_list_tag"],1],true],["__t0",["int","i32"],false],["__t1",["int","i32"],false]],"body":["seq",["call",null,["addrOfFn",[null,"__builtin_va_start"],["void"],[["ptr",["struct","__va_list_tag"]]],true],[["addrOfLocal","ap",["array",["struct","__va_list_tag"],1]],["var","fmt",["ptr",["const",["int","i8"]]]]]],["seq",["seq",["call","__t0",["addrOfFn",[null,"vsnprintf"],["int","i32"],[["ptr",["int","i8"]],["int","u64"],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false],[["var","s",["ptr",["int","i8"]]],["var","n",["int","u64"]],["var","fmt",["ptr",["const",["int","i8"]]]],["addrOfLocal","ap",["array",["struct","__va_list_tag"],1]]]],["seq",["setLocal","ret",["var","__t0",["int","i32"]]],["setLocal","__t1",["var","ret",["int","i32"]]]]],["seq",["call",null,["addrOfFn",[null,"__builtin_va_end"],["void"],[["ptr",["struct","__va_list_tag"]]],false],[["addrOfLocal","ap",["array",["struct","__va_list_tag"],1]]]],["return",["var","ret",["int","i32"]]]]]]}]}"###

end Musl.All.Src__stdio__snprintf
