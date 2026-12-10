import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `asctime.c` (`Musl.All.Src__time__asctime`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__time__asctime

core_tu tu r###"{"tuId":"asctime.c","cFile":"asctime.c","includes":["<time.h>"],"tags":[{"tag":"tm","isUnion":false,"size":56,"align":8,"fields":[["tm_sec",0,["int","i32"],null],["tm_min",4,["int","i32"],null],["tm_hour",8,["int","i32"],null],["tm_mday",12,["int","i32"],null],["tm_mon",16,["int","i32"],null],["tm_year",20,["int","i32"],null],["tm_wday",24,["int","i32"],null],["tm_yday",28,["int","i32"],null],["tm_isdst",32,["int","i32"],null],["tm_gmtoff",40,["int","i64"],null],["tm_zone",48,["ptr",["const",["int","i8"]]],null]]}],"globals":[[["asctime.c","__static_asctime_buf_0"],["array",["int","i8"],26],false,null]],"extProtos":[[[null,"__asctime_r"],["ptr",["int","i8"]],[["ptr",["const",["struct","tm"]]],["ptr",["int","i8"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"asctime"],"retTy":["ptr",["int","i8"]],"params":[["tm",["ptr",["const",["struct","tm"]]]]],"variadic":false,"locals":[["__t0",["ptr",["int","i8"]],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"__asctime_r"],["ptr",["int","i8"]],[["ptr",["const",["struct","tm"]]],["ptr",["int","i8"]]],false],[["var","tm",["ptr",["const",["struct","tm"]]]],["addrOfGlobal",["asctime.c","__static_asctime_buf_0"],["array",["int","i8"],26]]]],["return",["var","__t0",["ptr",["int","i8"]]]]]}]}"###

end Musl.All.Src__time__asctime
