import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `tool_time.c` (`Curl.Code.All.Src__toolx__tool_time`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Src__toolx__tool_time

core_tu tu r###"{"tuId":"tool_time.c","cFile":"tool_time.c","includes":["\"toolx/tool_time.h\""],"tags":[{"tag":"tm","isUnion":false,"size":56,"align":8,"fields":[["tm_sec",0,["int","i32"],null],["tm_min",4,["int","i32"],null],["tm_hour",8,["int","i32"],null],["tm_mday",12,["int","i32"],null],["tm_mon",16,["int","i32"],null],["tm_year",20,["int","i32"],null],["tm_wday",24,["int","i32"],null],["tm_yday",28,["int","i32"],null],["tm_isdst",32,["int","i32"],null],["tm_gmtoff",40,["int","i64"],null],["tm_zone",48,["ptr",["const",["int","i8"]]],null]]}],"globals":[],"extProtos":[[[null,"localtime_r"],["ptr",["struct","tm"]],[["ptr",["const",["int","i64"]]],["ptr",["struct","tm"]]],false]],"constAsserts":[["CURLE_BAD_FUNCTION_ARGUMENT","43"],["CURLE_OK","0"]],"fns":[{"sym":[null,"toolx_localtime"],"retTy":["int","u32"],"params":[["__param_intime",["int","i64"]],["store",["ptr",["struct","tm"]]]],"variadic":false,"locals":[["intime",["int","i64"],true],["tm",["ptr",["const",["struct","tm"]]],false],["__t0",["ptr",["struct","tm"]],false],["__t1",["ptr",["const",["struct","tm"]]],false]],"body":["seq",["store",["addrOfLocal","intime",["int","i64"]],["int","i64"],["var","__param_intime",["int","i64"]]],["seq",["seq",["call","__t0",["addrOfFn",[null,"localtime_r"],["ptr",["struct","tm"]],[["ptr",["const",["int","i64"]]],["ptr",["struct","tm"]]],false],[["addrOfLocal","intime",["int","i64"]],["var","store",["ptr",["struct","tm"]]]]],["seq",["setLocal","tm",["var","__t0",["ptr",["struct","tm"]]]],["setLocal","__t1",["var","tm",["ptr",["const",["struct","tm"]]]]]]],["seq",["ifElse",["unary","logNot",["var","tm",["ptr",["const",["struct","tm"]]]],["int","i32"]],["return",["cast",["int","u32"],["intLit","i32","43"]]],["skip"]],["return",["cast",["int","u32"],["intLit","i32","0"]]]]]]}]}"###

end Curl.Code.All.Src__toolx__tool_time
