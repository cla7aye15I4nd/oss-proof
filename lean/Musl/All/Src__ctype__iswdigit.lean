import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `iswdigit.c` (`Musl.All.Src__ctype__iswdigit`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__iswdigit

core_tu tu r###"{"tuId":"iswdigit.c","cFile":"iswdigit.c","includes":["<wctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"iswdigit"],["int","i32"],[["int","u32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"iswdigit"],"retTy":["int","i32"],"params":[["wc",["int","u32"]]],"variadic":false,"locals":[],"body":["return",["binary","lt",["binary","sub",["var","wc",["int","u32"]],["cast",["int","u32"],["intLit","i32","48"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","10"]],["int","i32"]]]},{"sym":[null,"__iswdigit_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswdigit"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"iswdigit_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswdigit"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__iswdigit
