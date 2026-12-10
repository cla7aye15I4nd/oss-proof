import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `__signbit.c` (`Musl.All.Src__math____signbit`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math____signbit

core_tu tu r###"{"tuId":"__signbit.c","cFile":"__signbit.c","includes":["\"libm.h\""],"tags":[{"tag":"__anon_signbit_c_6_2","isUnion":true,"size":8,"align":8,"fields":[["d",0,["flt","f64"],null],["i",0,["int","u64"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"__signbit"],"retTy":["int","i32"],"params":[["x",["flt","f64"]]],"variadic":false,"locals":[["y",["union","__anon_signbit_c_6_2"],true],["__t0",["int","u64"],false]],"body":["seq",["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","y",["union","__anon_signbit_c_6_2"]]],["intLit","i32","0"],["intLit","u64","8"]]],["store",["fieldAddr",["addrOfLocal","y",["union","__anon_signbit_c_6_2"]],"__anon_signbit_c_6_2","d"],["flt","f64"],["var","x",["flt","f64"]]]],["seq",["load","__t0",["fieldAddr",["addrOfLocal","y",["union","__anon_signbit_c_6_2"]],"__anon_signbit_c_6_2","i"],["int","u64"]],["return",["cast",["int","i32"],["binary","shr",["var","__t0",["int","u64"]],["intLit","i32","63"],["int","u64"]]]]]]}]}"###

end Musl.All.Src__math____signbit
