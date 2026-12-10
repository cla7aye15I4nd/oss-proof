import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strcopy.c` (`Curl.Code.All.Lib__curlx__strcopy`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Lib__curlx__strcopy

core_tu tu r###"{"tuId":"strcopy.c","cFile":"strcopy.c","includes":["\"curl_setup.h\"","\"curlx/strcopy.h\""],"tags":[],"globals":[],"extProtos":[[[null,"memcpy"],["ptr",["void"]],[["ptr",["void"]],["ptr",["const",["void"]]],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"curlx_strcopy"],"retTy":["void"],"params":[["dest",["ptr",["int","i8"]]],["dsize",["int","u64"]],["src",["ptr",["const",["int","i8"]]]],["slen",["int","u64"]]],"variadic":false,"locals":[["__t0",["ptr",["void"]],false],["__t1",["int","i8"],false],["__t2",["int","i8"],false]],"body":["seq",["whileLoop",["intLit","i32","1"],["ifElse",["unary","logNot",["intLit","i32","0"],["int","i32"]],["break"],["skip"]]],["ifElse",["binary","lt",["var","slen",["int","u64"]],["var","dsize",["int","u64"]],["int","i32"]],["seq",["call","__t0",["addrOfFn",[null,"memcpy"],["ptr",["void"]],[["ptr",["void"]],["ptr",["const",["void"]]],["int","u64"]],false],[["cast",["ptr",["void"]],["var","dest",["ptr",["int","i8"]]]],["cast",["ptr",["const",["void"]]],["var","src",["ptr",["const",["int","i8"]]]]],["var","slen",["int","u64"]]]],["seq",["setLocal","__t1",["cast",["int","i8"],["intLit","i32","0"]]],["store",["ptrAdd",["var","dest",["ptr",["int","i8"]]],["int","i8"],["var","slen",["int","u64"]]],["int","i8"],["var","__t1",["int","i8"]]]]],["ifElse",["var","dsize",["int","u64"]],["seq",["setLocal","__t2",["cast",["int","i8"],["intLit","i32","0"]]],["store",["ptrAdd",["var","dest",["ptr",["int","i8"]]],["int","i8"],["intLit","i32","0"]],["int","i8"],["var","__t2",["int","i8"]]]],["skip"]]]]}]}"###

end Curl.Code.All.Lib__curlx__strcopy
