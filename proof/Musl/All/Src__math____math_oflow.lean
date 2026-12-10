import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `__math_oflow.c` (`Musl.All.Src__math____math_oflow`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math____math_oflow

core_tu tu r###"{"tuId":"__math_oflow.c","cFile":"__math_oflow.c","includes":["\"libm.h\""],"tags":[],"globals":[],"extProtos":[[[null,"__math_xflow"],["flt","f64"],[["int","u32"],["flt","f64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"__math_oflow"],"retTy":["flt","f64"],"params":[["sign",["int","u32"]]],"variadic":false,"locals":[["__t0",["flt","f64"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"__math_xflow"],["flt","f64"],[["int","u32"],["flt","f64"]],false],[["var","sign",["int","u32"]],["fltLit","f64","8070450532247928832"]]],["return",["var","__t0",["flt","f64"]]]]}]}"###

end Musl.All.Src__math____math_oflow
