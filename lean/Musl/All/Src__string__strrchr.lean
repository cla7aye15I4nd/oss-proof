import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strrchr.c` (`Musl.All.Src__string__strrchr`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strrchr

core_tu tu r###"{"tuId":"strrchr.c","cFile":"strrchr.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"__memrchr"],["ptr",["void"]],[["ptr",["const",["void"]]],["int","i32"],["int","u64"]],false],[[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false]],"constAsserts":[],"fns":[{"sym":[null,"strrchr"],"retTy":["ptr",["int","i8"]],"params":[["s",["ptr",["const",["int","i8"]]]],["c",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","u64"],false],["__t1",["ptr",["void"]],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false],[["var","s",["ptr",["const",["int","i8"]]]]]],["seq",["call","__t1",["addrOfFn",[null,"__memrchr"],["ptr",["void"]],[["ptr",["const",["void"]]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["const",["void"]]],["var","s",["ptr",["const",["int","i8"]]]]],["var","c",["int","i32"]],["binary","add",["var","__t0",["int","u64"]],["cast",["int","u64"],["intLit","i32","1"]],["int","u64"]]]],["return",["cast",["ptr",["int","i8"]],["var","__t1",["ptr",["void"]]]]]]]}]}"###

end Musl.All.Src__string__strrchr
