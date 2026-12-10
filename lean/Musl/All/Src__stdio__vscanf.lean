import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `vscanf.c` (`Musl.All.Src__stdio__vscanf`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdio__vscanf

core_tu tu r###"{"tuId":"vscanf.c","cFile":"vscanf.c","includes":["<stdio.h>","<stdarg.h>"],"tags":[],"globals":[],"extProtos":[[[null,"vfscanf"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"vscanf"],"retTy":["int","i32"],"params":[["fmt",["ptr",["const",["int","i8"]]]],["ap",["ptr",["struct","__va_list_tag"]]]],"variadic":false,"locals":[["__t0",["ptr",["struct","_IO_FILE"]],false],["__t1",["int","i32"],false]],"body":["seq",["load","__t0",["addrOfGlobal",[null,"stdin"],["const",["ptr",["struct","_IO_FILE"]]]],["const",["ptr",["struct","_IO_FILE"]]]],["seq",["call","__t1",["addrOfFn",[null,"vfscanf"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false],[["var","__t0",["const",["ptr",["struct","_IO_FILE"]]]],["var","fmt",["ptr",["const",["int","i8"]]]],["var","ap",["ptr",["struct","__va_list_tag"]]]]],["return",["var","__t1",["int","i32"]]]]]},{"sym":[null,"__isoc99_vscanf"],"retTy":["int","i32"],"params":[["fmt",["ptr",["const",["int","i8"]]]],["ap",["ptr",["struct","__va_list_tag"]]]],"variadic":false,"locals":[["__t0",["ptr",["struct","_IO_FILE"]],false],["__t1",["int","i32"],false]],"body":["seq",["load","__t0",["addrOfGlobal",[null,"stdin"],["const",["ptr",["struct","_IO_FILE"]]]],["const",["ptr",["struct","_IO_FILE"]]]],["seq",["call","__t1",["addrOfFn",[null,"vfscanf"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["ptr",["const",["int","i8"]]],["ptr",["struct","__va_list_tag"]]],false],[["var","__t0",["const",["ptr",["struct","_IO_FILE"]]]],["var","fmt",["ptr",["const",["int","i8"]]]],["var","ap",["ptr",["struct","__va_list_tag"]]]]],["return",["var","__t1",["int","i32"]]]]]}]}"###

end Musl.All.Src__stdio__vscanf
