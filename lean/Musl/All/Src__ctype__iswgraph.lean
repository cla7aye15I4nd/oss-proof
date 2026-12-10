import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `iswgraph.c` (`Musl.All.Src__ctype__iswgraph`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__ctype__iswgraph

core_tu tu r###"{"tuId":"iswgraph.c","cFile":"iswgraph.c","includes":["<wctype.h>"],"tags":[],"globals":[],"extProtos":[[[null,"iswgraph"],["int","i32"],[["int","u32"]],false],[[null,"iswprint"],["int","i32"],[["int","u32"]],false],[[null,"iswspace"],["int","i32"],[["int","u32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"iswgraph"],"retTy":["int","i32"],"params":[["wc",["int","u32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false],["__t1",["int","i32"],false],["__t2",["int","i32"],false]],"body":["seq",["call","__t1",["addrOfFn",[null,"iswspace"],["int","i32"],[["int","u32"]],false],[["var","wc",["int","u32"]]]],["seq",["ifElse",["unary","logNot",["var","__t1",["int","i32"]],["int","i32"]],["seq",["call","__t2",["addrOfFn",[null,"iswprint"],["int","i32"],[["int","u32"]],false],[["var","wc",["int","u32"]]]],["setLocal","__t0",["unary","logNot",["unary","logNot",["var","__t2",["int","i32"]],["int","i32"]],["int","i32"]]]],["setLocal","__t0",["intLit","i32","0"]]],["return",["var","__t0",["int","i32"]]]]]},{"sym":[null,"__iswgraph_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswgraph"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"iswgraph_l"],"retTy":["int","i32"],"params":[["c",["int","u32"]],["l",["ptr",["struct","__musl_locale_struct"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"iswgraph"],["int","i32"],[["int","u32"]],false],[["var","c",["int","u32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__ctype__iswgraph
