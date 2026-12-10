import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `qsort_nr.c` (`Musl.All.Src__stdlib__qsort_nr`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdlib__qsort_nr

core_tu tu r###"{"tuId":"qsort_nr.c","cFile":"qsort_nr.c","includes":["<stdlib.h>"],"tags":[],"globals":[],"extProtos":[[[null,"__qsort_r"],["void"],[["ptr",["void"]],["int","u64"],["int","u64"],["fnPtr",["int","i32"],[["ptr",["const",["void"]]],["ptr",["const",["void"]]],["ptr",["void"]]],false],["ptr",["void"]]],false]],"constAsserts":[],"fns":[{"sym":["qsort_nr.c","wrapper_cmp"],"retTy":["int","i32"],"params":[["v1",["ptr",["const",["void"]]]],["v2",["ptr",["const",["void"]]]],["cmp",["ptr",["void"]]]],"variadic":false,"locals":[["__t0",["int","i32"],false]],"body":["seq",["call","__t0",["cast",["fnPtr",["int","i32"],[["ptr",["const",["void"]]],["ptr",["const",["void"]]]],false],["var","cmp",["ptr",["void"]]]],[["var","v1",["ptr",["const",["void"]]]],["var","v2",["ptr",["const",["void"]]]]]],["return",["var","__t0",["int","i32"]]]]},{"sym":[null,"qsort"],"retTy":["void"],"params":[["base",["ptr",["void"]]],["nel",["int","u64"]],["width",["int","u64"]],["cmp",["fnPtr",["int","i32"],[["ptr",["const",["void"]]],["ptr",["const",["void"]]]],false]]],"variadic":false,"locals":[],"body":["call",null,["addrOfFn",[null,"__qsort_r"],["void"],[["ptr",["void"]],["int","u64"],["int","u64"],["fnPtr",["int","i32"],[["ptr",["const",["void"]]],["ptr",["const",["void"]]],["ptr",["void"]]],false],["ptr",["void"]]],false],[["var","base",["ptr",["void"]]],["var","nel",["int","u64"]],["var","width",["int","u64"]],["addrOfFn",["qsort_nr.c","wrapper_cmp"],["int","i32"],[["ptr",["const",["void"]]],["ptr",["const",["void"]]],["ptr",["void"]]],false],["cast",["ptr",["void"]],["var","cmp",["fnPtr",["int","i32"],[["ptr",["const",["void"]]],["ptr",["const",["void"]]]],false]]]]]}]}"###

end Musl.All.Src__stdlib__qsort_nr
