import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `localtime.c` (`Musl.All.Src__time__localtime`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__time__localtime

core_tu tu r###"{"tuId":"localtime.c","cFile":"localtime.c","includes":["\"time_impl.h\""],"tags":[{"tag":"tm","isUnion":false,"size":56,"align":8,"fields":[["tm_sec",0,["int","i32"],null],["tm_min",4,["int","i32"],null],["tm_hour",8,["int","i32"],null],["tm_mday",12,["int","i32"],null],["tm_mon",16,["int","i32"],null],["tm_year",20,["int","i32"],null],["tm_wday",24,["int","i32"],null],["tm_yday",28,["int","i32"],null],["tm_isdst",32,["int","i32"],null],["tm_gmtoff",40,["int","i64"],null],["tm_zone",48,["ptr",["const",["int","i8"]]],null]]}],"globals":[[["localtime.c","__static_localtime_tm_0"],["struct","tm"],false,null]],"extProtos":[[[null,"__localtime_r"],["ptr",["struct","tm"]],[["ptr",["const",["int","i64"]]],["ptr",["struct","tm"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"localtime"],"retTy":["ptr",["struct","tm"]],"params":[["t",["ptr",["const",["int","i64"]]]]],"variadic":false,"locals":[["__t0",["ptr",["struct","tm"]],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"__localtime_r"],["ptr",["struct","tm"]],[["ptr",["const",["int","i64"]]],["ptr",["struct","tm"]]],false],[["var","t",["ptr",["const",["int","i64"]]]],["addrOfGlobal",["localtime.c","__static_localtime_tm_0"],["struct","tm"]]]],["return",["var","__t0",["ptr",["struct","tm"]]]]]}]}"###

end Musl.All.Src__time__localtime
