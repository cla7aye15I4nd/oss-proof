import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `__month_to_secs.c` (`Musl.All.Src__time____month_to_secs`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__time____month_to_secs

core_tu tu r###"{"tuId":"__month_to_secs.c","cFile":"__month_to_secs.c","includes":[],"tags":[],"globals":[[["__month_to_secs.c","__static___month_to_secs_secs_through_month_0"],["array",["const",["int","i32"]],12],true,["list",[["expr",["intLit","i32","0"]],["expr",["intLit","i32","2678400"]],["expr",["intLit","i32","5097600"]],["expr",["intLit","i32","7776000"]],["expr",["intLit","i32","10368000"]],["expr",["intLit","i32","13046400"]],["expr",["intLit","i32","15638400"]],["expr",["intLit","i32","18316800"]],["expr",["intLit","i32","20995200"]],["expr",["intLit","i32","23587200"]],["expr",["intLit","i32","26265600"]],["expr",["intLit","i32","28857600"]]]]]],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"__month_to_secs"],"retTy":["int","i32"],"params":[["month",["int","i32"]],["is_leap",["int","i32"]]],"variadic":false,"locals":[["t",["int","i32"],false],["__t0",["int","i32"],false],["__t1",["int","i32"],false],["__t2",["int","i32"],false]],"body":["seq",["seq",["load","__t0",["ptrAdd",["addrOfGlobal",["__month_to_secs.c","__static___month_to_secs_secs_through_month_0"],["array",["const",["int","i32"]],12]],["const",["int","i32"]],["var","month",["int","i32"]]],["const",["int","i32"]]],["setLocal","t",["var","__t0",["const",["int","i32"]]]]],["seq",["seq",["ifElse",["var","is_leap",["int","i32"]],["setLocal","__t1",["unary","logNot",["unary","logNot",["binary","ge",["var","month",["int","i32"]],["intLit","i32","2"],["int","i32"]],["int","i32"]],["int","i32"]]],["setLocal","__t1",["intLit","i32","0"]]],["ifElse",["var","__t1",["int","i32"]],["seq",["setLocal","t",["binary","add",["var","t",["int","i32"]],["intLit","i32","86400"],["int","i32"]]],["setLocal","__t2",["var","t",["int","i32"]]]],["skip"]]],["return",["var","t",["int","i32"]]]]]}]}"###

end Musl.All.Src__time____month_to_secs
