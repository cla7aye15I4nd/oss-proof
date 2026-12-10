import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `gmtime.c` (`Musl.All.Src__time__gmtime`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__time__gmtime

core_tu tu r###"{"tuId":"gmtime.c","cFile":"gmtime.c","includes":["\"time_impl.h\"","<errno.h>"],"tags":[{"tag":"tm","isUnion":false,"size":56,"align":8,"fields":[["tm_sec",0,["int","i32"],null],["tm_min",4,["int","i32"],null],["tm_hour",8,["int","i32"],null],["tm_mday",12,["int","i32"],null],["tm_mon",16,["int","i32"],null],["tm_year",20,["int","i32"],null],["tm_wday",24,["int","i32"],null],["tm_yday",28,["int","i32"],null],["tm_isdst",32,["int","i32"],null],["tm_gmtoff",40,["int","i64"],null],["tm_zone",48,["ptr",["const",["int","i8"]]],null]]}],"globals":[[["gmtime.c","__static_gmtime_tm_0"],["struct","tm"],false,null]],"extProtos":[[[null,"__gmtime_r"],["ptr",["struct","tm"]],[["ptr",["const",["int","i64"]]],["ptr",["struct","tm"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"gmtime"],"retTy":["ptr",["struct","tm"]],"params":[["t",["ptr",["const",["int","i64"]]]]],"variadic":false,"locals":[["__t0",["ptr",["struct","tm"]],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"__gmtime_r"],["ptr",["struct","tm"]],[["ptr",["const",["int","i64"]]],["ptr",["struct","tm"]]],false],[["var","t",["ptr",["const",["int","i64"]]]],["addrOfGlobal",["gmtime.c","__static_gmtime_tm_0"],["struct","tm"]]]],["return",["var","__t0",["ptr",["struct","tm"]]]]]}]}"###

end Musl.All.Src__time__gmtime
