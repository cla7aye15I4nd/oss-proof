import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `vquic.c` (`Curl.Code.All.Lib__vquic__vquic`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Lib__vquic__vquic

core_tu tu r###"{"tuId":"vquic.c","cFile":"vquic.c","includes":["\"curl_setup.h\"","\"urldata.h\"","\"vquic/vquic.h\"","\"vtls/vtls.h\"","\"curl_trc.h\""],"tags":[],"globals":[],"extProtos":[],"constAsserts":[["CURLE_NOT_BUILT_IN","4"]],"fns":[{"sym":[null,"Curl_conn_may_http3"],"retTy":["int","u32"],"params":[["data",["ptr",["struct","Curl_easy"]]],["conn",["ptr",["struct","connectdata"]]]],"variadic":false,"locals":[["__t0",["ptr",["struct","Curl_easy"]],false],["__t1",["ptr",["struct","connectdata"]],false]],"body":["seq",["setLocal","__t0",["var","data",["ptr",["struct","Curl_easy"]]]],["seq",["setLocal","__t1",["var","conn",["ptr",["struct","connectdata"]]]],["seq",["whileLoop",["intLit","i32","1"],["ifElse",["unary","logNot",["intLit","i32","0"],["int","i32"]],["break"],["skip"]]],["return",["cast",["int","u32"],["intLit","i32","4"]]]]]]}]}"###

end Curl.Code.All.Lib__vquic__vquic
