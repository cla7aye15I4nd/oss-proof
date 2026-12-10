import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `iswxdigit.c` (`Musl.All.Src__ctype__iswxdigit`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__iswxdigit

core_tu tu r###"{"tuId":"iswxdigit.c","cFile":"iswxdigit.c","includes":["<wctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"iswxdigit"],["int","i32"],[["int","u32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"iswxdigit"],"retTy":["int","i32"],"params":[["wc",["int","u32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["ifElse",["binary","lt",["binary","sub",["var","wc",["int","u32"]],["cast",["int","u32"],["intLit","i32","48"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","10"]],["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["setLocal","__t0",["unary","logNot",["unary","logNot",["binary","lt",["binary","sub",["binary","bitOr",["var","wc",["int","u32"]],["cast",["int","u32"],["intLit","i32","32"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","97"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","6"]],["int","i32"]],["int","i32"]],["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"__iswxdigit_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswxdigit"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"iswxdigit_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswxdigit"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__iswxdigit
