import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `fabsl.c` (`Musl.All.Src__math__fabsl`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math__fabsl

core_tu tu r###"{"tuId":"fabsl.c","cFile":"fabsl.c","includes":["\"libm.h\""],"tags":[],"globals":[],"extProtos":[[[null,"fabs"],["flt","f64"],[["flt","f64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"fabsl"],"retTy":["flt","f64"],"params":[["x",["flt","f64"]]],"variadic":false,"locals":[["__t0",["flt","f64"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"fabs"],["flt","f64"],[["flt","f64"]],false],[["cast",["flt","f64"],["var","x",["flt","f64"]]]]],["return",["cast",["flt","f64"],["var","__t0",["flt","f64"]]]]]}]}"###

end Musl.All.Src__math__fabsl
