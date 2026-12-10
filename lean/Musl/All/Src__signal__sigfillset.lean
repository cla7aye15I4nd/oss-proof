import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `sigfillset.c` (`Musl.All.Src__signal__sigfillset`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__signal__sigfillset

core_tu tu r###"{"tuId":"sigfillset.c","cFile":"sigfillset.c","includes":["<signal.h>","<limits.h>"],"tags":[{"tag":"__sigset_t","isUnion":false,"size":128,"align":8,"fields":[["__val",0,["array",["int","u64"],16],null]]}],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"sigfillset"],"retTy":["int","i32"],"params":[["set",["ptr",["struct","__sigset_t"]]]],"variadic":false,"locals":[["__t0",["int","u64"],false],["__t1",["int","u64"],false]],"body":["seq",["seq",["setLocal","__t0",["intLit","u64","18446744058677166079"]],["store",["ptrAdd",["fieldAddr",["var","set",["ptr",["struct","__sigset_t"]]],"__sigset_t","__val"],["int","u64"],["intLit","i32","0"]],["int","u64"],["var","__t0",["int","u64"]]]],["seq",["ifElse",["binary","gt",["intLit","i32","65"],["intLit","i32","65"],["int","i32"]],["seq",["setLocal","__t1",["intLit","u64","18446744073709551615"]],["store",["ptrAdd",["fieldAddr",["var","set",["ptr",["struct","__sigset_t"]]],"__sigset_t","__val"],["int","u64"],["intLit","i32","1"]],["int","u64"],["var","__t1",["int","u64"]]]],["skip"]],["return",["intLit","i32","0"]]]]}]}"###

end Musl.All.Src__signal__sigfillset
