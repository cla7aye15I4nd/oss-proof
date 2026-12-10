import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `ispunct.c` (`Musl.All.Src__ctype__ispunct`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__ispunct

core_tu tu r###"{"tuId":"ispunct.c","cFile":"ispunct.c","includes":["<ctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"isalnum"],["int","i32"],[["int","i32"]],false],[[null,"isgraph"],["int","i32"],[["int","i32"]],false],[[null,"ispunct"],["int","i32"],[["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"ispunct"],"retTy":["int","i32"],"params":[["c",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false],["__t1",["int","i32"],false],["__t2",["int","i32"],false],["__t3",["int","i32"],false]],"body":["seq",["ifElse",["intLit","i32","0"],["seq",["call","__t1",["addrOfFn",[null,"isgraph"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["setLocal","__t2",["var","__t1",["int","i32"]]]],["setLocal","__t2",["binary","lt",["binary","sub",["cast",["int","u32"],["var","c",["int","i32"]]],["cast",["int","u32"],["intLit","i32","33"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","94"]],["int","i32"]]]],["seq",["ifElse",["var","__t2",["int","i32"]],["seq",["call","__t3",["addrOfFn",[null,"isalnum"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["setLocal","__t0",["unary","logNot",["unary","logNot",["unary","logNot",["var","__t3",["int","i32"]],["int","i32"]],["int","i32"]],["int","i32"]]]],["setLocal","__t0",["intLit","i32","0"]]],["return",["var","__t0",["int","i32"]]]]]},{"sym":[null,"__ispunct_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"ispunct"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"ispunct_l"],"retTy":["int","i32"],"params":[["c",["int","i32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"ispunct"],["int","i32"],[["int","i32"]],false],[["var","c",["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__ispunct
