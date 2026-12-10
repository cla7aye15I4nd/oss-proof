import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `frexpl.c` (`Musl.All.Src__math__frexpl`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math__frexpl

core_tu tu r###"{"tuId":"frexpl.c","cFile":"frexpl.c","includes":["\"libm.h\""],"tags":[],"globals":[],"extProtos":[[[null,"frexp"],["flt","f64"],[["flt","f64"],["ptr",["int","i32"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"frexpl"],"retTy":["flt","f64"],"params":[["x",["flt","f64"]],["e",["ptr",["int","i32"]]]],"variadic":false,"locals":[["__t0",["flt","f64"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"frexp"],["flt","f64"],[["flt","f64"],["ptr",["int","i32"]]],false],[["cast",["flt","f64"],["var","x",["flt","f64"]]],["var","e",["ptr",["int","i32"]]]]],["return",["cast",["flt","f64"],["var","__t0",["flt","f64"]]]]]}]}"###

end Musl.All.Src__math__frexpl
