import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `isalnum.c` (`Musl.All.Src__ctype__isalnum`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__isalnum

core_tu tu r###"{"tuId":"isalnum.c","cFile":"isalnum.c","includes":["<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"isalnum"],["int","i32"],[["int","i32"]],false],[[null,"isalpha"],["int","i32"],[["int","i32"]],false],[[null,"isdigit"],["int","i32"],[["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"isalnum"],"retTy":["int","i32"],"params":[["c",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false],["__t1",["int","i32"],false],["__t2",["int","i32"],false],["__t3",["int","i32"],false],["__t4",["int","i32"],false]],"body":["seq",["ifElse",["intLit","i32","0"],["seq",["call","__t1",["addrOfFn",[null,"isalpha"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["setLocal","__t2",["var","__t1",["int","i32"]]]],["setLocal","__t2",["binary","lt",["binary","sub",["binary","bitOr",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","32"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","97"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","26"]],["int","i32"]]]],["seq",["ifElse",["var","__t2",["int","i32"]],["setLocal","__t0",["intLit","i32","1"]],["seq",["ifElse",["intLit","i32","0"],["seq",["call","__t3",["addrOfFn",[null,"isdigit"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["setLocal","__t4",["var","__t3",["int","i32"]]]],["setLocal","__t4",["binary","lt",["binary","sub",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","48"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","10"]],["int","i32"]]]],["setLocal","__t0",["unary","logNot",["unary","logNot",["var","__t4",["int","i32"]],["int","i32"]],["int","i32"]]]]],["return",["var","__t0",["int","i32"]]]]]},{"sym":[null,"__isalnum_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isalnum"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"isalnum_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"isalnum"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__isalnum
