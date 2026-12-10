import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `isblank.c` (`Musl.All.Src__ctype__isblank`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__isblank

core_tu tu r###"{"tuId":"isblank.c","cFile":"isblank.c","includes":["<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"isblank"],["int","i32"],[["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"isblank"],"retTy":["int","i32"],"params":[["c",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["ifElse",["binary","eq",["var","c",["int","i32"]],["intLit","i32","32"],["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["setLocal","__t0",["unary","logNot",["unary","logNot",["binary","eq",["var","c",["int","i32"]],["intLit","i32","9"],["int","i32"]],["int","i32"]],["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"__isblank_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isblank"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"isblank_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isblank"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__isblank
