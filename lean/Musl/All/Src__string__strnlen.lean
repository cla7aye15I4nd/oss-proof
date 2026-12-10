import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strnlen.c` (`Musl.All.Src__string__strnlen`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strnlen

core_tu tu r###"{"tuId":"strnlen.c","cFile":"strnlen.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"memchr"],["ptr",["void"]],[["ptr",["const",["void"]]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"strnlen"],"retTy":["int","u64"],"params":[["s",["ptr",["const",["int","i8"]]]],["n",["int","u64"]]],"variadic":false,"locals":[["p",["ptr",["const",["int","i8"]]],false],["__t0",["ptr",["void"]],false],["__t1",["int","u64"],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"memchr"],["ptr",["void"]],[["ptr",["const",["void"]]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["const",["void"]]],["var","s",["ptr",["const",["int","i8"]]]]],["intLit","i32","0"],["var","n",["int","u64"]]]],["setLocal","p",["cast",["ptr",["const",["int","i8"]]],["var","__t0",["ptr",["void"]]]]]],["seq",["ifElse",["var","p",["ptr",["const",["int","i8"]]]],["setLocal","__t1",["cast",["int","u64"],["ptrDiff",["var","p",["ptr",["const",["int","i8"]]]],["var","s",["ptr",["const",["int","i8"]]]],["const",["int","i8"]]]]],["setLocal","__t1",["var","n",["int","u64"]]]],["return",["var","__t1",["int","u64"]]]]]}]}"###

end Musl.All.Src__string__strnlen
