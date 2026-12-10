import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `fabs.c` (`Musl.All.Src__math__fabs`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math__fabs

core_tu tu r###"{"tuId":"fabs.c","cFile":"fabs.c","includes":["<math.h>","<stdint.h>"],"tags":[{"tag":"__anon_fabs_c_6_2","isUnion":true,"size":8,"align":8,"fields":[["f",0,["flt","f64"],null],["i",0,["int","u64"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"fabs"],"retTy":["flt","f64"],"params":[["x",["flt","f64"]]],"variadic":false,"locals":[["u",["union","__anon_fabs_c_6_2"],true],["__t0",["int","u64"],false],["__t1",["int","u64"],false],["__t2",["flt","f64"],false]],"body":["seq",["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","u",["union","__anon_fabs_c_6_2"]]],["intLit","i32","0"],["intLit","u64","8"]]],["store",["fieldAddr",["addrOfLocal","u",["union","__anon_fabs_c_6_2"]],"__anon_fabs_c_6_2","f"],["flt","f64"],["var","x",["flt","f64"]]]],["seq",["seq",["load","__t0",["fieldAddr",["addrOfLocal","u",["union","__anon_fabs_c_6_2"]],"__anon_fabs_c_6_2","i"],["int","u64"]],["seq",["setLocal","__t1",["binary","bitAnd",["var","__t0",["int","u64"]],["binary","div",["unary","neg",["intLit","u64","1"],["int","u64"]],["cast",["int","u64"],["intLit","i32","2"]],["int","u64"]],["int","u64"]]],["store",["fieldAddr",["addrOfLocal","u",["union","__anon_fabs_c_6_2"]],"__anon_fabs_c_6_2","i"],["int","u64"],["var","__t1",["int","u64"]]]]],["seq",["load","__t2",["fieldAddr",["addrOfLocal","u",["union","__anon_fabs_c_6_2"]],"__anon_fabs_c_6_2","f"],["flt","f64"]],["return",["var","__t2",["flt","f64"]]]]]]}]}"###

end Musl.All.Src__math__fabs
