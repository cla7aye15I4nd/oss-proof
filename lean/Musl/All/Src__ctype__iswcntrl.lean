import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `iswcntrl.c` (`Musl.All.Src__ctype__iswcntrl`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__iswcntrl

core_tu tu r###"{"tuId":"iswcntrl.c","cFile":"iswcntrl.c","includes":["<wctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"iswcntrl"],["int","i32"],[["int","u32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"iswcntrl"],"retTy":["int","i32"],"params":[["wc",["int","u32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["setLocal","__t0",["intLit","i32","0"]],["seq",["ifElse",["unary","logNot",["var","__t0",["int","i32"]],["int","i32"]],["ifElse",["binary","lt",["var","wc",["int","u32"]],["cast",["int","u32"],["intLit","i32","32"]],["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["skip"]],["skip"]],["seq",["ifElse",["unary","logNot",["var","__t0",["int","i32"]],["int","i32"]],["ifElse",["binary","lt",["binary","sub",["var","wc",["int","u32"]],["cast",["int","u32"],["intLit","i32","127"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","33"]],["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["skip"]],["skip"]],["seq",["ifElse",["unary","logNot",["var","__t0",["int","i32"]],["int","i32"]],["ifElse",["binary","lt",["binary","sub",["var","wc",["int","u32"]],["cast",["int","u32"],["intLit","i32","8232"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","2"]],["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["skip"]],["skip"]],["seq",["ifElse",["unary","logNot",["var","__t0",["int","i32"]],["int","i32"]],["ifElse",["binary","lt",["binary","sub",["var","wc",["int","u32"]],["cast",["int","u32"],["intLit","i32","65529"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","3"]],["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["skip"]],["skip"]],["return",["var","__t0",["int","i32"]]]]]]]]},{"sym":[null,"__iswcntrl_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswcntrl"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"iswcntrl_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswcntrl"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__iswcntrl
