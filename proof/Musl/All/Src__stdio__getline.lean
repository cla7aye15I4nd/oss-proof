import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `getline.c` (`Musl.All.Src__stdio__getline`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdio__getline

core_tu tu r###"{"tuId":"getline.c","cFile":"getline.c","includes":["<stdio.h>"],"tags":[],"globals":[],"extProtos":[[[null,"getdelim"],["int","i64"],[["ptr",["ptr",["int","i8"]]],["ptr",["int","u64"]],["int","i32"],["ptr",["struct","_IO_FILE"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"getline"],"retTy":["int","i64"],"params":[["s",["ptr",["ptr",["int","i8"]]]],["n",["ptr",["int","u64"]]],["f",["ptr",["struct","_IO_FILE"]]]],"variadic":false,"locals":[["__t0",["int","i64"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"getdelim"],["int","i64"],[["ptr",["ptr",["int","i8"]]],["ptr",["int","u64"]],["int","i32"],["ptr",["struct","_IO_FILE"]]],false],[["var","s",["ptr",["ptr",["int","i8"]]]],["var","n",["ptr",["int","u64"]]],["intLit","i32","10"],["var","f",["ptr",["struct","_IO_FILE"]]]]],["return",["var","__t0",["int","i64"]]]]}]}"###

end Musl.All.Src__stdio__getline
