import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `ctime_r.c` (`Musl.All.Src__time__ctime_r`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__time__ctime_r

core_tu tu r###"{"tuId":"ctime_r.c","cFile":"ctime_r.c","includes":["<time.h>"],"tags":[{"tag":"tm","isUnion":false,"size":56,"align":8,"fields":[["tm_sec",0,["int","i32"],null],["tm_min",4,["int","i32"],null],["tm_hour",8,["int","i32"],null],["tm_mday",12,["int","i32"],null],["tm_mon",16,["int","i32"],null],["tm_year",20,["int","i32"],null],["tm_wday",24,["int","i32"],null],["tm_yday",28,["int","i32"],null],["tm_isdst",32,["int","i32"],null],["tm_gmtoff",40,["int","i64"],null],["tm_zone",48,["ptr",["const",["int","i8"]]],null]]}],"globals":[],"extProtos":[[[null,"asctime_r"],["ptr",["int","i8"]],[["ptr",["const",["struct","tm"]]],["ptr",["int","i8"]]],false],[[null,"localtime_r"],["ptr",["struct","tm"]],[["ptr",["const",["int","i64"]]],["ptr",["struct","tm"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"ctime_r"],"retTy":["ptr",["int","i8"]],"params":[["t",["ptr",["const",["int","i64"]]]],["buf",["ptr",["int","i8"]]]],"variadic":false,"locals":[["tm",["struct","tm"],true],["tm_p",["ptr",["struct","tm"]],false],["__t0",["ptr",["struct","tm"]],false],["__t1",["ptr",["int","i8"]],false],["__t2",["ptr",["int","i8"]],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"localtime_r"],["ptr",["struct","tm"]],[["ptr",["const",["int","i64"]]],["ptr",["struct","tm"]]],false],[["var","t",["ptr",["const",["int","i64"]]]],["addrOfLocal","tm",["struct","tm"]]]],["setLocal","tm_p",["var","__t0",["ptr",["struct","tm"]]]]],["seq",["ifElse",["var","tm_p",["ptr",["struct","tm"]]],["seq",["call","__t1",["addrOfFn",[null,"asctime_r"],["ptr",["int","i8"]],[["ptr",["const",["struct","tm"]]],["ptr",["int","i8"]]],false],[["var","tm_p",["ptr",["struct","tm"]]],["var","buf",["ptr",["int","i8"]]]]],["setLocal","__t2",["var","__t1",["ptr",["int","i8"]]]]],["setLocal","__t2",["nullPtr",["int","i8"]]]],["return",["var","__t2",["ptr",["int","i8"]]]]]]}]}"###

end Musl.All.Src__time__ctime_r
