import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `sigemptyset.c` (`Musl.All.Src__signal__sigemptyset`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__signal__sigemptyset

core_tu tu r###"{"tuId":"sigemptyset.c","cFile":"sigemptyset.c","includes":["<signal.h>","<string.h>"],"tags":[{"tag":"__sigset_t","isUnion":false,"size":128,"align":8,"fields":[["__val",0,["array",["int","u64"],16],null]]}],"globals":[],"extProtos":[],"constAsserts":[["sizeof(long)","8"]],"fns":[{"sym":[null,"sigemptyset"],"retTy":["int","i32"],"params":[["set",["ptr",["struct","__sigset_t"]]]],"variadic":false,"locals":[["__t0",["int","u64"],false],["__t1",["int","i32"],false],["__t2",["int","u64"],false],["__t3",["int","i32"],false],["__t4",["int","u64"],false],["__t5",["int","u64"],false]],"body":["seq",["seq",["setLocal","__t0",["cast",["int","u64"],["intLit","i32","0"]]],["store",["ptrAdd",["fieldAddr",["var","set",["ptr",["struct","__sigset_t"]]],"__sigset_t","__val"],["int","u64"],["intLit","i32","0"]],["int","u64"],["var","__t0",["int","u64"]]]],["seq",["seq",["ifElse",["binary","eq",["intLit","u64","8"],["cast",["int","u64"],["intLit","i32","4"]],["int","i32"]],["setLocal","__t1",["intLit","i32","1"]],["setLocal","__t1",["unary","logNot",["unary","logNot",["binary","gt",["intLit","i32","65"],["intLit","i32","65"],["int","i32"]],["int","i32"]],["int","i32"]]]],["ifElse",["var","__t1",["int","i32"]],["seq",["setLocal","__t2",["cast",["int","u64"],["intLit","i32","0"]]],["store",["ptrAdd",["fieldAddr",["var","set",["ptr",["struct","__sigset_t"]]],"__sigset_t","__val"],["int","u64"],["intLit","i32","1"]],["int","u64"],["var","__t2",["int","u64"]]]],["skip"]]],["seq",["seq",["ifElse",["binary","eq",["intLit","u64","8"],["cast",["int","u64"],["intLit","i32","4"]],["int","i32"]],["setLocal","__t3",["unary","logNot",["unary","logNot",["binary","gt",["intLit","i32","65"],["intLit","i32","65"],["int","i32"]],["int","i32"]],["int","i32"]]],["setLocal","__t3",["intLit","i32","0"]]],["ifElse",["var","__t3",["int","i32"]],["seq",["seq",["setLocal","__t4",["cast",["int","u64"],["intLit","i32","0"]]],["store",["ptrAdd",["fieldAddr",["var","set",["ptr",["struct","__sigset_t"]]],"__sigset_t","__val"],["int","u64"],["intLit","i32","2"]],["int","u64"],["var","__t4",["int","u64"]]]],["seq",["setLocal","__t5",["cast",["int","u64"],["intLit","i32","0"]]],["store",["ptrAdd",["fieldAddr",["var","set",["ptr",["struct","__sigset_t"]]],"__sigset_t","__val"],["int","u64"],["intLit","i32","3"]],["int","u64"],["var","__t5",["int","u64"]]]]],["skip"]]],["return",["intLit","i32","0"]]]]]}]}"###

end Musl.All.Src__signal__sigemptyset
