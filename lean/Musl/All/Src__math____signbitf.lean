import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `__signbitf.c` (`Musl.All.Src__math____signbitf`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math____signbitf

core_tu tu r###"{"tuId":"__signbitf.c","cFile":"__signbitf.c","includes":["\"libm.h\""],"tags":[{"tag":"__anon_signbitf_c_6_2","isUnion":true,"size":4,"align":4,"fields":[["f",0,["flt","f32"],null],["i",0,["int","u32"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"__signbitf"],"retTy":["int","i32"],"params":[["x",["flt","f32"]]],"variadic":false,"locals":[["y",["union","__anon_signbitf_c_6_2"],true],["__t0",["int","u32"],false]],"body":["seq",["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","y",["union","__anon_signbitf_c_6_2"]]],["intLit","i32","0"],["intLit","u64","4"]]],["store",["fieldAddr",["addrOfLocal","y",["union","__anon_signbitf_c_6_2"]],"__anon_signbitf_c_6_2","f"],["flt","f32"],["var","x",["flt","f32"]]]],["seq",["load","__t0",["fieldAddr",["addrOfLocal","y",["union","__anon_signbitf_c_6_2"]],"__anon_signbitf_c_6_2","i"],["int","u32"]],["return",["cast",["int","i32"],["binary","shr",["var","__t0",["int","u32"]],["intLit","i32","31"],["int","u32"]]]]]]}]}"###

end Musl.All.Src__math____signbitf
