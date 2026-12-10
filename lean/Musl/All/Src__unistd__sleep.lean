import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `sleep.c` (`Musl.All.Src__unistd__sleep`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__unistd__sleep

core_tu tu r###"{"tuId":"sleep.c","cFile":"sleep.c","includes":["<unistd.h>","<time.h>"],"tags":[{"tag":"timespec","isUnion":false,"size":16,"align":8,"fields":[["tv_sec",0,["int","i64"],null],["tv_nsec",8,["int","i64"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[[null,"nanosleep"],["int","i32"],[["ptr",["const",["struct","timespec"]]],["ptr",["struct","timespec"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"sleep"],"retTy":["int","u32"],"params":[["seconds",["int","u32"]]],"variadic":false,"locals":[["tv",["struct","timespec"],true],["__t0",["int","i32"],false],["__t1",["int","i64"],false]],"body":["seq",["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","tv",["struct","timespec"]]],["intLit","i32","0"],["intLit","u64","16"]]],["store",["fieldAddr",["addrOfLocal","tv",["struct","timespec"]],"timespec","tv_sec"],["int","i64"],["cast",["int","i64"],["var","seconds",["int","u32"]]]]],["seq",["seq",["call","__t0",["addrOfFn",[null,"nanosleep"],["int","i32"],[["ptr",["const",["struct","timespec"]]],["ptr",["struct","timespec"]]],false],[["addrOfLocal","tv",["struct","timespec"]],["addrOfLocal","tv",["struct","timespec"]]]],["ifElse",["var","__t0",["int","i32"]],["seq",["load","__t1",["fieldAddr",["addrOfLocal","tv",["struct","timespec"]],"timespec","tv_sec"],["int","i64"]],["return",["cast",["int","u32"],["var","__t1",["int","i64"]]]]],["skip"]]],["return",["cast",["int","u32"],["intLit","i32","0"]]]]]}]}"###

end Musl.All.Src__unistd__sleep
