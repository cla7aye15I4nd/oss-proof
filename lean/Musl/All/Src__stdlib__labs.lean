import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `labs.c` (`Musl.All.Src__stdlib__labs`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdlib__labs

core_tu tu r###"{"tuId":"labs.c","cFile":"labs.c","includes":["<stdlib.h>"],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"labs"],"retTy":["int","i64"],"params":[["a",["int","i64"]]],"variadic":false,"locals":[["__t0",["int","i64"],false]],"body":["seq",["ifElse",["binary","gt",["var","a",["int","i64"]],["cast",["int","i64"],["intLit","i32","0"]],["int","i32"]],["setLocal","__t0",["var","a",["int","i64"]]],["setLocal","__t0",["unary","neg",["var","a",["int","i64"]],["int","i64"]]]],["return",["var","__t0",["int","i64"]]]]}]}"###

end Musl.All.Src__stdlib__labs
