import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `llabs.c` (`Musl.All.Src__stdlib__llabs`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdlib__llabs

core_tu tu r###"{"tuId":"llabs.c","cFile":"llabs.c","includes":["<stdlib.h>"],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"llabs"],"retTy":["int","i64"],"params":[["a",["int","i64"]]],"variadic":false,"locals":[["__t0",["int","i64"],false]],"body":["seq",["ifElse",["binary","gt",["var","a",["int","i64"]],["cast",["int","i64"],["intLit","i32","0"]],["int","i32"]],["setLocal","__t0",["var","a",["int","i64"]]],["setLocal","__t0",["unary","neg",["var","a",["int","i64"]],["int","i64"]]]],["return",["var","__t0",["int","i64"]]]]}]}"###

end Musl.All.Src__stdlib__llabs
