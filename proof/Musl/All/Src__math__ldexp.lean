import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `ldexp.c` (`Musl.All.Src__math__ldexp`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math__ldexp

core_tu tu r###"{"tuId":"ldexp.c","cFile":"ldexp.c","includes":["<math.h>"],"tags":[],"globals":[],"extProtos":[[[null,"scalbn"],["flt","f64"],[["flt","f64"],["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"ldexp"],"retTy":["flt","f64"],"params":[["x",["flt","f64"]],["n",["int","i32"]]],"variadic":false,"locals":[["__t0",["flt","f64"],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"scalbn"],["flt","f64"],[["flt","f64"],["int","i32"]],false],[["var","x",["flt","f64"]],["var","n",["int","i32"]]]],["return",["var","__t0",["flt","f64"]]]]}]}"###

end Musl.All.Src__math__ldexp
