import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `__fpclassify.c` (`Musl.All.Src__math____fpclassify`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__math____fpclassify

core_tu tu r###"{"tuId":"__fpclassify.c","cFile":"__fpclassify.c","includes":["<math.h>","<stdint.h>"],"tags":[{"tag":"__anon_fpclassify_c_6_2","isUnion":true,"size":8,"align":8,"fields":[["f",0,["flt","f64"],null],["i",0,["int","u64"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"__fpclassify"],"retTy":["int","i32"],"params":[["x",["flt","f64"]]],"variadic":false,"locals":[["u",["union","__anon_fpclassify_c_6_2"],true],["e",["int","i32"],false],["__t0",["int","u64"],false],["__t1",["int","u64"],false],["__t2",["int","i32"],false],["__t3",["int","u64"],false],["__t4",["int","i32"],false]],"body":["seq",["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","u",["union","__anon_fpclassify_c_6_2"]]],["intLit","i32","0"],["intLit","u64","8"]]],["store",["fieldAddr",["addrOfLocal","u",["union","__anon_fpclassify_c_6_2"]],"__anon_fpclassify_c_6_2","f"],["flt","f64"],["var","x",["flt","f64"]]]],["seq",["seq",["load","__t0",["fieldAddr",["addrOfLocal","u",["union","__anon_fpclassify_c_6_2"]],"__anon_fpclassify_c_6_2","i"],["int","u64"]],["setLocal","e",["cast",["int","i32"],["binary","bitAnd",["binary","shr",["var","__t0",["int","u64"]],["intLit","i32","52"],["int","u64"]],["cast",["int","u64"],["intLit","i32","2047"]],["int","u64"]]]]],["seq",["ifElse",["unary","logNot",["var","e",["int","i32"]],["int","i32"]],["seq",["load","__t1",["fieldAddr",["addrOfLocal","u",["union","__anon_fpclassify_c_6_2"]],"__anon_fpclassify_c_6_2","i"],["int","u64"]],["seq",["ifElse",["binary","shl",["var","__t1",["int","u64"]],["intLit","i32","1"],["int","u64"]],["setLocal","__t2",["intLit","i32","3"]],["setLocal","__t2",["intLit","i32","2"]]],["return",["var","__t2",["int","i32"]]]]],["skip"]],["seq",["ifElse",["binary","eq",["var","e",["int","i32"]],["intLit","i32","2047"],["int","i32"]],["seq",["load","__t3",["fieldAddr",["addrOfLocal","u",["union","__anon_fpclassify_c_6_2"]],"__anon_fpclassify_c_6_2","i"],["int","u64"]],["seq",["ifElse",["binary","shl",["var","__t3",["int","u64"]],["intLit","i32","12"],["int","u64"]],["setLocal","__t4",["intLit","i32","0"]],["setLocal","__t4",["intLit","i32","1"]]],["return",["var","__t4",["int","i32"]]]]],["skip"]],["return",["intLit","i32","4"]]]]]]}]}"###

end Musl.All.Src__math____fpclassify
