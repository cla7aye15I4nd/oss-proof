import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strcasestr.c` (`Musl.All.Src__string__strcasestr`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strcasestr

core_tu tu r###"{"tuId":"strcasestr.c","cFile":"strcasestr.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false],[[null,"strncasecmp"],["int","i32"],[["ptr",["const",["int","i8"]]],["ptr",["const",["int","i8"]]],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"strcasestr"],"retTy":["ptr",["int","i8"]],"params":[["h",["ptr",["const",["int","i8"]]]],["n",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["l",["int","u64"],false],["__t0",["int","u64"],false],["__t1",["int","i8"],false],["__t2",["ptr",["const",["int","i8"]]],false],["__t3",["int","i32"],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false],[["var","n",["ptr",["const",["int","i8"]]]]]],["setLocal","l",["var","__t0",["int","u64"]]]],["seq",["ifElse",["unary","logNot",["var","l",["int","u64"]],["int","i32"]],["return",["var","h",["ptr",["const",["int","i8"]]]]],["skip"]],["seq",["whileLoop",["intLit","i32","1"],["seq",["load","__t1",["var","h",["ptr",["const",["int","i8"]]]],["const",["int","i8"]]],["seq",["ifElse",["unary","logNot",["var","__t1",["const",["int","i8"]]],["int","i32"]],["break"],["skip"]],["seq",["seq",["call","__t3",["addrOfFn",[null,"strncasecmp"],["int","i32"],[["ptr",["const",["int","i8"]]],["ptr",["const",["int","i8"]]],["int","u64"]],false],[["var","h",["ptr",["const",["int","i8"]]]],["var","n",["ptr",["const",["int","i8"]]]],["var","l",["int","u64"]]]],["ifElse",["unary","logNot",["var","__t3",["int","i32"]],["int","i32"]],["return",["var","h",["ptr",["const",["int","i8"]]]]],["skip"]]],["seq",["setLocal","__t2",["var","h",["ptr",["const",["int","i8"]]]]],["setLocal","h",["ptrAdd",["var","__t2",["ptr",["const",["int","i8"]]]],["const",["int","i8"]],["intLit","i64","1"]]]]]]]],["return",["nullPtr",["int","i8"]]]]]]}]}"###

end Musl.All.Src__string__strcasestr
