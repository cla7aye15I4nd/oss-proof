import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `div.c` (`Musl.All.Src__stdlib__div`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdlib__div

core_tu tu r###"{"tuId":"div.c","cFile":"div.c","includes":["<stdlib.h>"],"tags":[{"tag":"div_t","isUnion":false,"size":8,"align":4,"fields":[["quot",0,["int","i32"],null],["rem",4,["int","i32"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"div"],"retTy":["struct","div_t"],"params":[["num",["int","i32"]],["den",["int","i32"]]],"variadic":false,"locals":[["__t0",["struct","div_t"],true],["__t1",["struct","div_t"],false]],"body":["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","__t0",["struct","div_t"]]],["intLit","i32","0"],["intLit","u64","8"]]],["seq",["store",["fieldAddr",["addrOfLocal","__t0",["struct","div_t"]],"div_t","quot"],["int","i32"],["binary","div",["var","num",["int","i32"]],["var","den",["int","i32"]],["int","i32"]]],["seq",["store",["fieldAddr",["addrOfLocal","__t0",["struct","div_t"]],"div_t","rem"],["int","i32"],["binary","mod",["var","num",["int","i32"]],["var","den",["int","i32"]],["int","i32"]]],["seq",["load","__t1",["addrOfLocal","__t0",["struct","div_t"]],["struct","div_t"]],["return",["var","__t1",["struct","div_t"]]]]]]]}]}"###

end Musl.All.Src__stdlib__div
