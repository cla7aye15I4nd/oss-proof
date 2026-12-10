import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `iswupper.c` (`Musl.All.Src__ctype__iswupper`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__iswupper

core_tu tu r###"{"tuId":"iswupper.c","cFile":"iswupper.c","includes":["<wctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"iswupper"],["int","i32"],[["int","u32"]],false],[[null,"towlower"],["int","u32"],[["int","u32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"iswupper"],"retTy":["int","i32"],"params":[["wc",["int","u32"]]],"variadic":false,"locals":[["__t0",["int","u32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"towlower"],["int","u32"],[["int","u32"]],false],[["var","wc",["int","u32"]]]],["return",["binary","ne",["var","__t0",["int","u32"]],["var","wc",["int","u32"]],["int","i32"]]]]},{"sym":[null,"__iswupper_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswupper"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"iswupper_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswupper"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__iswupper
