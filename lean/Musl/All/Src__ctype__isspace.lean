import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `isspace.c` (`Musl.All.Src__ctype__isspace`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__isspace

core_tu tu r###"{"tuId":"isspace.c","cFile":"isspace.c","includes":["<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"isspace"],["int","i32"],[["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"isspace"],"retTy":["int","i32"],"params":[["c",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["ifElse",["binary","eq",["var","c",["int","i32"]],["intLit","i32","32"],["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["setLocal","__t0",["unary","logNot",["unary","logNot",["binary","lt",["binary","sub",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","9"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","5"]],["int","i32"]],["int","i32"]],["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"__isspace_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isspace"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"isspace_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isspace"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__isspace
