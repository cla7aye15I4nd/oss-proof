import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `tolower.c` (`Musl.All.Src__ctype__tolower`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__tolower

core_tu tu r###"{"tuId":"tolower.c","cFile":"tolower.c","includes":["<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"isupper"],["int","i32"],[["int","i32"]],false],[[null,"tolower"],["int","i32"],[["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"tolower"],"retTy":["int","i32"],"params":[["c",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false],["__t1",["int","i32"],false]],"body":["seq",["seq",["ifElse",["intLit","i32","0"],["seq",["call","__t0",["addrOfFn",[null,"isupper"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["setLocal","__t1",["var","__t0",["int","i32"]]]],["setLocal","__t1",["binary","lt",["binary","sub",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","65"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","26"]],["int","i32"]]]],["ifElse",["var","__t1",["int","i32"]],["return",["binary","bitOr",["var","c",["int","i32"]],["intLit","i32","32"],["int","i32"]]],["skip"]]],["return",["var","c",["int","i32"]]]]},{"sym":[null,"__tolower_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"tolower"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"tolower_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"tolower"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__tolower
