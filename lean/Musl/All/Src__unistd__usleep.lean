import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `usleep.c` (`Musl.All.Src__unistd__usleep`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__unistd__usleep

core_tu tu r###"{"tuId":"usleep.c","cFile":"usleep.c","includes":["<unistd.h>","<time.h>"],"tags":[{"tag":"timespec","isUnion":false,"size":16,"align":8,"fields":[["tv_sec",0,["int","i64"],null],["tv_nsec",8,["int","i64"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[[null,"nanosleep"],["int","i32"],[["ptr",["const",["struct","timespec"]]],["ptr",["struct","timespec"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"usleep"],"retTy":["int","i32"],"params":[["useconds",["int","u32"]]],"variadic":false,"locals":[["tv",["struct","timespec"],true],["__t0",["int","i32"],false]],"body":["seq",["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","tv",["struct","timespec"]]],["intLit","i32","0"],["intLit","u64","16"]]],["seq",["store",["fieldAddr",["addrOfLocal","tv",["struct","timespec"]],"timespec","tv_sec"],["int","i64"],["cast",["int","i64"],["binary","div",["var","useconds",["int","u32"]],["cast",["int","u32"],["intLit","i32","1000000"]],["int","u32"]]]],["store",["fieldAddr",["addrOfLocal","tv",["struct","timespec"]],"timespec","tv_nsec"],["int","i64"],["cast",["int","i64"],["binary","mul",["binary","mod",["var","useconds",["int","u32"]],["cast",["int","u32"],["intLit","i32","1000000"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","1000"]],["int","u32"]]]]]],["seq",["call","__t0",["addrOfFn",[null,"nanosleep"],["int","i32"],[["ptr",["const",["struct","timespec"]]],["ptr",["struct","timespec"]]],false],[["addrOfLocal","tv",["struct","timespec"]],["addrOfLocal","tv",["struct","timespec"]]]],["return",["var","__t0",["int","i32"]]]]]}]}"###

end Musl.All.Src__unistd__usleep
