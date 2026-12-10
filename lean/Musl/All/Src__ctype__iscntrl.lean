import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `iscntrl.c` (`Musl.All.Src__ctype__iscntrl`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__iscntrl

core_tu tu r###"{"tuId":"iscntrl.c","cFile":"iscntrl.c","includes":["<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"iscntrl"],["int","i32"],[["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"iscntrl"],"retTy":["int","i32"],"params":[["c",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["ifElse",["binary","lt",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","32"]],["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["setLocal","__t0",["unary","logNot",["unary","logNot",["binary","eq",["var","c",["int","i32"]],["intLit","i32","127"],["int","i32"]],["int","i32"]],["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"__iscntrl_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iscntrl"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"iscntrl_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iscntrl"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__iscntrl
