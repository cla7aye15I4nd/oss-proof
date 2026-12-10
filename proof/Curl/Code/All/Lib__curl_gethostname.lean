import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `curl_gethostname.c` (`Curl.Code.All.Lib__curl_gethostname`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Lib__curl_gethostname

core_tu tu r###"{"tuId":"curl_gethostname.c","cFile":"curl_gethostname.c","includes":["\"curl_setup.h\"","\"curl_gethostname.h\"","\"curlx/strcopy.h\""],"tags":[],"globals":[],"extProtos":[[[null,"gethostname"],["int","i32"],[["ptr",["int","i8"]],["int","u64"]],false],[[null,"strchr"],["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]],["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"Curl_gethostname"],"retTy":["int","i32"],"params":[["name",["ptr",["int","i8"]]],["namelen",["int","u64"]]],"variadic":false,"locals":[["err",["int","i32"],false],["dot",["ptr",["int","i8"]],false],["__t0",["int","i8"],false],["__t1",["int","i32"],false],["__t2",["int","i32"],false],["__t3",["int","i8"],false],["__t4",["ptr",["int","i8"]],false],["__t5",["ptr",["int","i8"]],false],["__t6",["int","i8"],false]],"body":["seq",["seq",["setLocal","__t0",["cast",["int","i8"],["intLit","i32","0"]]],["store",["ptrAdd",["var","name",["ptr",["int","i8"]]],["int","i8"],["intLit","i32","0"]],["int","i8"],["var","__t0",["int","i8"]]]],["seq",["seq",["call","__t1",["addrOfFn",[null,"gethostname"],["int","i32"],[["ptr",["int","i8"]],["int","u64"]],false],[["var","name",["ptr",["int","i8"]]],["var","namelen",["int","u64"]]]],["seq",["setLocal","err",["var","__t1",["int","i32"]]],["setLocal","__t2",["var","err",["int","i32"]]]]],["seq",["seq",["setLocal","__t3",["cast",["int","i8"],["intLit","i32","0"]]],["store",["ptrAdd",["var","name",["ptr",["int","i8"]]],["int","i8"],["binary","sub",["var","namelen",["int","u64"]],["cast",["int","u64"],["intLit","i32","1"]],["int","u64"]]],["int","i8"],["var","__t3",["int","i8"]]]],["seq",["ifElse",["var","err",["int","i32"]],["return",["var","err",["int","i32"]]],["skip"]],["seq",["seq",["call","__t4",["addrOfFn",[null,"strchr"],["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]],["int","i32"]],false],[["var","name",["ptr",["int","i8"]]],["intLit","i32","46"]]],["seq",["setLocal","dot",["var","__t4",["ptr",["int","i8"]]]],["setLocal","__t5",["var","dot",["ptr",["int","i8"]]]]]],["seq",["ifElse",["var","dot",["ptr",["int","i8"]]],["seq",["setLocal","__t6",["cast",["int","i8"],["intLit","i32","0"]]],["store",["var","dot",["ptr",["int","i8"]]],["int","i8"],["var","__t6",["int","i8"]]]],["skip"]],["return",["intLit","i32","0"]]]]]]]]}]}"###

end Curl.Code.All.Lib__curl_gethostname
