import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `wcslen.c` (`Musl.All.Src__string__wcslen`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__wcslen

core_tu tu r###"{"tuId":"wcslen.c","cFile":"wcslen.c","includes":["<wchar.h>"],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"wcslen"],"retTy":["int","u64"],"params":[["s",["ptr",["const",["int","i32"]]]]],"variadic":false,"locals":[["a",["ptr",["const",["int","i32"]]],false],["__t0",["ptr",["const",["int","i32"]]],false],["__t1",["int","i32"],false],["__t2",["ptr",["const",["int","i32"]]],false]],"body":["seq",["seq",["seq",["setLocal","a",["var","s",["ptr",["const",["int","i32"]]]]],["setLocal","__t0",["var","a",["ptr",["const",["int","i32"]]]]]],["whileLoop",["intLit","i32","1"],["seq",["load","__t1",["var","s",["ptr",["const",["int","i32"]]]],["const",["int","i32"]]],["seq",["ifElse",["unary","logNot",["var","__t1",["const",["int","i32"]]],["int","i32"]],["break"],["skip"]],["seq",["setLocal","__t2",["var","s",["ptr",["const",["int","i32"]]]]],["setLocal","s",["ptrAdd",["var","__t2",["ptr",["const",["int","i32"]]]],["const",["int","i32"]],["intLit","i64","1"]]]]]]]],["return",["cast",["int","u64"],["ptrDiff",["var","s",["ptr",["const",["int","i32"]]]],["var","a",["ptr",["const",["int","i32"]]]],["const",["int","i32"]]]]]]}]}"###

end Musl.All.Src__string__wcslen
