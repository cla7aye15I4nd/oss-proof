import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `difftime.c` (`Musl.All.Src__time__difftime`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__time__difftime

core_tu tu r###"{"tuId":"difftime.c","cFile":"difftime.c","includes":["<time.h>"],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"difftime"],"retTy":["flt","f64"],"params":[["t1",["int","i64"]],["t0",["int","i64"]]],"variadic":false,"locals":[],"body":["return",["cast",["flt","f64"],["binary","sub",["var","t1",["int","i64"]],["var","t0",["int","i64"]],["int","i64"]]]]}]}"###

end Musl.All.Src__time__difftime
