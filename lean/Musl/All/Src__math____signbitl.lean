import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `__signbitl.c` (`Musl.All.Src__math____signbitl`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math____signbitl

core_tu tu r###"{"tuId":"__signbitl.c","cFile":"__signbitl.c","includes":["\"libm.h\""],"tags":[],"globals":[],"extProtos":[[[null,"__signbit"],["int","i32"],[["flt","f64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"__signbitl"],"retTy":["int","i32"],"params":[["x",["flt","f64"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"__signbit"],["int","i32"],[["flt","f64"]],false],[["cast",["flt","f64"],["var","x",["flt","f64"]]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__math____signbitl
