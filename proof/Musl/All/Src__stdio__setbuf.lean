import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `setbuf.c` (`Musl.All.Src__stdio__setbuf`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdio__setbuf

core_tu tu r###"{"tuId":"setbuf.c","cFile":"setbuf.c","includes":["<stdio.h>"],"tags":[],"globals":[],"extProtos":[[[null,"setvbuf"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["ptr",["int","i8"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"setbuf"],"retTy":["void"],"params":[["f",["ptr",["struct","_IO_FILE"]]],["buf",["ptr",["int","i8"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false],["__t1",["int","i32"],false]],"body":["seq",["ifElse",["var","buf",["ptr",["int","i8"]]],["setLocal","__t0",["intLit","i32","0"]],["setLocal","__t0",["intLit","i32","2"]]],["call","__t1",["addrOfFn",[null,"setvbuf"],["int","i32"],[["ptr",["struct","_IO_FILE"]],["ptr",["int","i8"]],["int","i32"],["int","u64"]],false],[["var","f",["ptr",["struct","_IO_FILE"]]],["var","buf",["ptr",["int","i8"]]],["var","__t0",["int","i32"]],["cast",["int","u64"],["intLit","i32","4096"]]]]]}]}"###

end Musl.All.Src__stdio__setbuf
