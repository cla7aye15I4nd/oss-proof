import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `printf.c` (`Musl.All.Src__stdio__printf`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdio__printf

core_tu tu r###"{"tuId":"printf.c","cFile":"printf.c","includes":["<stdio.h>","<stdarg.h>"],"tags":[],"globals":[],"extProtos":[[[null,"__builtin_va_end"],["void"],[["ptr",["struct","__va_list_tag"]]],false],[[null,"__builtin_va_start"],["void"],[["ptr",["struct","__va_list_tag"]]],true],[[null,"vfprintf"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"printf"],"retTy":["int","i32"],"params":[["fmt",["ptr",["const",["int","i8"]]]]],"variadic":true,"locals":[["ret",["int","i32"],false],["ap",["array",["struct","__va_list_tag"],1],true],["__t0",["ptr",["struct","_IO_FILE"]],false],["__t1",["int","i32"],false],["__t2",["int","i32"],false]],"body":["seq",["call",null,["addrOfFn",[null,"__builtin_va_start"],["void"],[["ptr",["struct","__va_list_tag"]]],true],[["addrOfLocal","ap",["array",["struct","__va_list_tag"],1]],["var","fmt",["ptr",["const",["int","i8"]]]]]],["seq",["seq",["load","__t0",["addrOfGlobal",[null,"stdout"],["const",["ptr",["struct","_IO_FILE"]]]],["const",["ptr",["struct","_IO_FILE"]]]],["seq",["call","__t1",["addrOfFn",[null,"vfprintf"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false],[["var","__t0",["const",["ptr",["struct","_IO_FILE"]]]],["var","fmt",["ptr",["const",["int","i8"]]]],["addrOfLocal","ap",["array",["struct","__va_list_tag"],1]]]],["seq",["setLocal","ret",["var","__t1",["int","i32"]]],["setLocal","__t2",["var","ret",["int","i32"]]]]]],["seq",["call",null,["addrOfFn",[null,"__builtin_va_end"],["void"],[["ptr",["struct","__va_list_tag"]]],false],[["addrOfLocal","ap",["array",["struct","__va_list_tag"],1]]]],["return",["var","ret",["int","i32"]]]]]]}]}"###

end Musl.All.Src__stdio__printf
