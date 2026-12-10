import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `iswblank.c` (`Musl.All.Src__ctype__iswblank`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__iswblank

core_tu tu r###"{"tuId":"iswblank.c","cFile":"iswblank.c","includes":["<wctype.h>","<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"isblank"],["int","i32"],[["int","i32"]],false],[[null,"iswblank"],["int","i32"],[["int","u32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"iswblank"],"retTy":["int","i32"],"params":[["wc",["int","u32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isblank"],["int","i32"],[["int","i32"]],false],[["cast",["int","i32"],["var","wc",["int","u32"]]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"__iswblank_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswblank"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"iswblank_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswblank"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__iswblank
