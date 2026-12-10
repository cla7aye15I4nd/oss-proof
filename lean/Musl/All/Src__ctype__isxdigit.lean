import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `isxdigit.c` (`Musl.All.Src__ctype__isxdigit`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__isxdigit

core_tu tu r###"{"tuId":"isxdigit.c","cFile":"isxdigit.c","includes":["<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"isdigit"],["int","i32"],[["int","i32"]],false],[[null,"isxdigit"],["int","i32"],[["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"isxdigit"],"retTy":["int","i32"],"params":[["c",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false],["__t1",["int","i32"],false],["__t2",["int","i32"],false]],"body":["seq",["ifElse",["intLit","i32","0"],["seq",["call","__t1",["addrOfFn",[null,"isdigit"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["setLocal","__t2",["var","__t1",["int","i32"]]]],["setLocal","__t2",["binary","lt",["binary","sub",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","48"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","10"]],["int","i32"]]]],["seq",["ifElse",["var","__t2",["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["setLocal","__t0",["unary","logNot",["unary","logNot",["binary","lt",["binary","sub",["binary","bitOr",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","32"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","97"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","6"]],["int","i32"]],["int","i32"]],["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]]},{"sym":[null,"__isxdigit_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isxdigit"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"isxdigit_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isxdigit"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__isxdigit
