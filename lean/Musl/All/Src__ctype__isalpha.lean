import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `isalpha.c` (`Musl.All.Src__ctype__isalpha`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__isalpha

core_tu tu r###"{"tuId":"isalpha.c","cFile":"isalpha.c","includes":["<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"isalpha"],["int","i32"],[["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"isalpha"],"retTy":["int","i32"],"params":[["c",["int","i32"]]],"variadic":false,"locals":[],"body":["return",["binary","lt",["binary","sub",["binary","bitOr",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","32"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","97"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","26"]],["int","i32"]]]},{"sym":[null,"__isalpha_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isalpha"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"isalpha_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isalpha"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__isalpha
