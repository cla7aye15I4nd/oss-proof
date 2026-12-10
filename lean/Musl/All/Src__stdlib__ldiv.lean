import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `ldiv.c` (`Musl.All.Src__stdlib__ldiv`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdlib__ldiv

core_tu tu r###"{"tuId":"ldiv.c","cFile":"ldiv.c","includes":["<stdlib.h>"],"tags":[{"tag":"ldiv_t","isUnion":false,"size":16,"align":8,"fields":[["quot",0,["int","i64"],null],["rem",8,["int","i64"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"ldiv"],"retTy":["struct","ldiv_t"],"params":[["num",["int","i64"]],["den",["int","i64"]]],"variadic":false,"locals":[["__t0",["struct","ldiv_t"],true],["__t1",["struct","ldiv_t"],false]],"body":["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","__t0",["struct","ldiv_t"]]],["intLit","i32","0"],["intLit","u64","16"]]],["seq",["store",["fieldAddr",["addrOfLocal","__t0",["struct","ldiv_t"]],"ldiv_t","quot"],["int","i64"],["binary","div",["var","num",["int","i64"]],["var","den",["int","i64"]],["int","i64"]]],["seq",["store",["fieldAddr",["addrOfLocal","__t0",["struct","ldiv_t"]],"ldiv_t","rem"],["int","i64"],["binary","mod",["var","num",["int","i64"]],["var","den",["int","i64"]],["int","i64"]]],["seq",["load","__t1",["addrOfLocal","__t0",["struct","ldiv_t"]],["struct","ldiv_t"]],["return",["var","__t1",["struct","ldiv_t"]]]]]]]}]}"###

end Musl.All.Src__stdlib__ldiv
