import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `iswalnum.c` (`Musl.All.Src__ctype__iswalnum`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__iswalnum

core_tu tu r###"{"tuId":"iswalnum.c","cFile":"iswalnum.c","includes":["<wctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"iswalnum"],["int","i32"],[["int","u32"]],false],[[null,"iswalpha"],["int","i32"],[["int","u32"]],false],[[null,"iswdigit"],["int","i32"],[["int","u32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"iswalnum"],"retTy":["int","i32"],"params":[["wc",["int","u32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false],["__t1",["int","i32"],false],["__t2",["int","i32"],false]],"body":["seq",["seq",["ifElse",["intLit","i32","0"],["seq",["call","__t0",["addrOfFn",[null,"iswdigit"],["int","i32"],[["int","u32"]],false],[["var","wc",["int","u32"]]]],["setLocal","__t1",["var","__t0",["int","i32"]]]],["setLocal","__t1",["binary","lt",["binary","sub",["var","wc",["int","u32"]],["cast",["int","u32"],["intLit","i32","48"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","10"]],["int","i32"]]]],["ifElse",["var","__t1",["int","i32"]],["return",["intLit","i32","1"]],["skip"]]],["seq",["call","__t2",["addrOfFn",[null,"iswalpha"],["int","i32"],[["int","u32"]],false],[["var","wc",["int","u32"]]]],["return",["var","__t2",["int","i32"]]]]]},{"sym":[null,"__iswalnum_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswalnum"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"iswalnum_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswalnum"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__iswalnum
