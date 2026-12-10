import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `lldiv.c` (`Musl.All.Src__stdlib__lldiv`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdlib__lldiv

core_tu tu r###"{"tuId":"lldiv.c","cFile":"lldiv.c","includes":["<stdlib.h>"],"tags":[{"tag":"lldiv_t","isUnion":false,"size":16,"align":8,"fields":[["quot",0,["int","i64"],null],["rem",8,["int","i64"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"lldiv"],"retTy":["struct","lldiv_t"],"params":[["num",["int","i64"]],["den",["int","i64"]]],"variadic":false,"locals":[["__t0",["struct","lldiv_t"],true],["__t1",["struct","lldiv_t"],false]],"body":["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","__t0",["struct","lldiv_t"]]],["intLit","i32","0"],["intLit","u64","16"]]],["seq",["store",["fieldAddr",["addrOfLocal","__t0",["struct","lldiv_t"]],"lldiv_t","quot"],["int","i64"],["binary","div",["var","num",["int","i64"]],["var","den",["int","i64"]],["int","i64"]]],["seq",["store",["fieldAddr",["addrOfLocal","__t0",["struct","lldiv_t"]],"lldiv_t","rem"],["int","i64"],["binary","mod",["var","num",["int","i64"]],["var","den",["int","i64"]],["int","i64"]]],["seq",["load","__t1",["addrOfLocal","__t0",["struct","lldiv_t"]],["struct","lldiv_t"]],["return",["var","__t1",["struct","lldiv_t"]]]]]]]}]}"###

end Musl.All.Src__stdlib__lldiv
