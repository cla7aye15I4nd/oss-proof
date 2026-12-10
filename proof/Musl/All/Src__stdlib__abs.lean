import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `abs.c` (`Musl.All.Src__stdlib__abs`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdlib__abs

core_tu tu r###"{"tuId":"abs.c","cFile":"abs.c","includes":["<stdlib.h>"],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"abs"],"retTy":["int","i32"],"params":[["a",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["ifElse",["binary","gt",["var","a",["int","i32"]],["intLit","i32","0"],["int","i32"]],["setLocal","__t0",["var","a",["int","i32"]]],["setLocal","__t0",["unary","neg",["var","a",["int","i32"]],["int","i32"]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__stdlib__abs
