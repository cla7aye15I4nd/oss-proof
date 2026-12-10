import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `getenv.c` (`Curl.Code.All.Lib__getenv`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Lib__getenv

core_tu tu r###"{"tuId":"getenv.c","cFile":"getenv.c","includes":["\"curl_setup.h\""],"tags":[],"globals":[],"extProtos":[[[null,"getenv"],["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]]],false]],"constAsserts":[],"fns":[{"sym":[null,"curl_getenv"],"retTy":["ptr",["int","i8"]],"params":[["variable",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["env",["ptr",["int","i8"]],false],["__t0",["ptr",["int","i8"]],false],["__t1",["int","i32"],false],["__t2",["int","i8"],false],["__t3",["fnPtr",["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]]],false],false],["__t4",["ptr",["int","i8"]],false],["__t5",["ptr",["int","i8"]],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"getenv"],["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]]],false],[["var","variable",["ptr",["const",["int","i8"]]]]]],["setLocal","env",["var","__t0",["ptr",["int","i8"]]]]],["seq",["ifElse",["var","env",["ptr",["int","i8"]]],["seq",["load","__t2",["ptrAdd",["var","env",["ptr",["int","i8"]]],["int","i8"],["intLit","i32","0"]],["int","i8"]],["setLocal","__t1",["unary","logNot",["unary","logNot",["cast",["int","i32"],["var","__t2",["int","i8"]]],["int","i32"]],["int","i32"]]]],["setLocal","__t1",["intLit","i32","0"]]],["seq",["ifElse",["var","__t1",["int","i32"]],["seq",["load","__t3",["addrOfGlobal",[null,"Curl_cstrdup"],["fnPtr",["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]]],false]],["fnPtr",["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]]],false]],["seq",["call","__t4",["var","__t3",["fnPtr",["ptr",["int","i8"]],[["ptr",["const",["int","i8"]]]],false]],[["var","env",["ptr",["int","i8"]]]]],["setLocal","__t5",["var","__t4",["ptr",["int","i8"]]]]]],["setLocal","__t5",["nullPtr",["int","i8"]]]],["return",["var","__t5",["ptr",["int","i8"]]]]]]]}]}"###

end Curl.Code.All.Lib__getenv
