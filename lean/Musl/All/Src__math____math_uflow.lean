import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `__math_uflow.c` (`Musl.All.Src__math____math_uflow`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math____math_uflow

core_tu tu r###"{"tuId":"__math_uflow.c","cFile":"__math_uflow.c","includes":["\"libm.h\""],"tags":[],"globals":[],"extProtos":[[[null,"__math_xflow"],["flt","f64"],[["int","u32"],["flt","f64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"__math_uflow"],"retTy":["flt","f64"],"params":[["sign",["int","u32"]]],"variadic":false,"locals":[["__t0",["flt","f64"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"__math_xflow"],["flt","f64"],[["int","u32"],["flt","f64"]],false],[["var","sign",["int","u32"]],["fltLit","f64","1152921504606846976"]]],["return",["var","__t0",["flt","f64"]]]]}]}"###

end Musl.All.Src__math____math_uflow
