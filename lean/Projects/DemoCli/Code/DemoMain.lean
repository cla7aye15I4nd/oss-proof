import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `demo_main.c` (`DemoCli.Code.DemoMain`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace DemoCli.Code.DemoMain

core_tu tu r###"{"tuId":"demo_main.c","cFile":"demo_main.c","includes":[],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":["demo_main.c","clamp_count"],"retTy":["int","i32"],"params":[["n",["int","i32"]]],"variadic":false,"locals":[],"body":["seq",["ifElse",["binary","lt",["var","n",["int","i32"]],["intLit","i32","0"],["int","i32"]],["return",["intLit","i32","0"]],["skip"]],["seq",["ifElse",["binary","gt",["var","n",["int","i32"]],["intLit","i32","10"],["int","i32"]],["return",["intLit","i32","10"]],["skip"]],["return",["var","n",["int","i32"]]]]]},{"sym":[null,"main"],"retTy":["int","i32"],"params":[["argc",["int","i32"]],["argv",["ptr",["ptr",["int","i8"]]]]],"variadic":false,"locals":[["__t0",["ptr",["ptr",["int","i8"]]],false],["limit",["int","i32"],false],["__t1",["int","i32"],false],["i",["int","i32"],false],["acc",["int","i32"],false],["__t2",["int","i32"],false],["__t3",["int","i32"],false]],"body":["seq",["setLocal","__t0",["var","argv",["ptr",["ptr",["int","i8"]]]]],["seq",["seq",["call","__t1",["addrOfFn",["demo_main.c","clamp_count"],["int","i32"],[["int","i32"]],false],[["var","argc",["int","i32"]]]],["setLocal","limit",["var","__t1",["int","i32"]]]],["seq",["setLocal","i",["intLit","i32","0"]],["seq",["setLocal","acc",["intLit","i32","0"]],["seq",["whileLoop",["binary","lt",["var","i",["int","i32"]],["var","limit",["int","i32"]],["int","i32"]],["seq",["seq",["setLocal","acc",["binary","add",["var","acc",["int","i32"]],["var","i",["int","i32"]],["int","i32"]]],["setLocal","__t2",["var","acc",["int","i32"]]]],["seq",["setLocal","i",["binary","add",["var","i",["int","i32"]],["intLit","i32","1"],["int","i32"]]],["setLocal","__t3",["var","i",["int","i32"]]]]]],["return",["var","acc",["int","i32"]]]]]]]]}]}"###

end DemoCli.Code.DemoMain
