import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `__math_xflow.c` (`Musl.All.Src__math____math_xflow`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math____math_xflow

core_tu tu r###"{"tuId":"__math_xflow.c","cFile":"__math_xflow.c","includes":["\"libm.h\""],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":["__math_xflow.c","eval_as_double"],"retTy":["flt","f64"],"params":[["x",["flt","f64"]]],"variadic":false,"locals":[["y",["flt","f64"],false]],"body":["seq",["setLocal","y",["var","x",["flt","f64"]]],["return",["var","y",["flt","f64"]]]]},{"sym":["__math_xflow.c","fp_barrier"],"retTy":["flt","f64"],"params":[["x",["flt","f64"]]],"variadic":false,"locals":[["y",["flt","f64"],false]],"body":["seq",["setLocal","y",["var","x",["flt","f64"]]],["return",["var","y",["flt","f64"]]]]},{"sym":[null,"__math_xflow"],"retTy":["flt","f64"],"params":[["sign",["int","u32"]],["y",["flt","f64"]]],"variadic":false,"locals":[["__t0",["flt","f64"],false],["__t1",["flt","f64"],false],["__t2",["flt","f64"],false]],"body":["seq",["ifElse",["var","sign",["int","u32"]],["setLocal","__t0",["unary","neg",["var","y",["flt","f64"]],["flt","f64"]]],["setLocal","__t0",["var","y",["flt","f64"]]]],["seq",["call","__t1",["addrOfFn",["__math_xflow.c","fp_barrier"],["flt","f64"],[["flt","f64"]],false],[["var","__t0",["flt","f64"]]]],["seq",["call","__t2",["addrOfFn",["__math_xflow.c","eval_as_double"],["flt","f64"],[["flt","f64"]],false],[["binary","mul",["var","__t1",["flt","f64"]],["var","y",["flt","f64"]],["flt","f64"]]]],["return",["var","__t2",["flt","f64"]]]]]]}]}"###

end Musl.All.Src__math____math_xflow
