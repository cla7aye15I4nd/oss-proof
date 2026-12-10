import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `isprint.c` (`Musl.All.Src__ctype__isprint`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__isprint

core_tu tu r###"{"tuId":"isprint.c","cFile":"isprint.c","includes":["<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"isprint"],["int","i32"],[["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"isprint"],"retTy":["int","i32"],"params":[["c",["int","i32"]]],"variadic":false,"locals":[],"body":["return",["binary","lt",["binary","sub",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","32"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","95"]],["int","i32"]]]},{"sym":[null,"__isprint_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isprint"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"isprint_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isprint"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__isprint
