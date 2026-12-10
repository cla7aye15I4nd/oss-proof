import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `__fpclassifyl.c` (`Musl.All.Src__math____fpclassifyl`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math____fpclassifyl

core_tu tu r###"{"tuId":"__fpclassifyl.c","cFile":"__fpclassifyl.c","includes":["\"libm.h\""],"tags":[],"globals":[],"extProtos":[[[null,"__fpclassify"],["int","i32"],[["flt","f64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"__fpclassifyl"],"retTy":["int","i32"],"params":[["x",["flt","f64"]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"__fpclassify"],["int","i32"],[["flt","f64"]],false],[["cast",["flt","f64"],["var","x",["flt","f64"]]]]],["return",["var","__t0",["int","i32"]]]]}]}"###

end Musl.All.Src__math____fpclassifyl
