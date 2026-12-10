import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `sigismember.c` (`Musl.All.Src__signal__sigismember`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__signal__sigismember

core_tu tu r###"{"tuId":"sigismember.c","cFile":"sigismember.c","includes":["<signal.h>"],"tags":[{"tag":"__sigset_t","isUnion":false,"size":128,"align":8,"fields":[["__val",0,["array",["int","u64"],16],null]]}],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"sigismember"],"retTy":["int","i32"],"params":[["set",["ptr",["const",["struct","__sigset_t"]]]],["sig",["int","i32"]]],"variadic":false,"locals":[["s",["int","u32"],false],["__t0",["int","u64"],false]],"body":["seq",["setLocal","s",["cast",["int","u32"],["binary","sub",["var","sig",["int","i32"]],["intLit","i32","1"],["int","i32"]]]],["seq",["ifElse",["binary","ge",["var","s",["int","u32"]],["cast",["int","u32"],["binary","sub",["intLit","i32","65"],["intLit","i32","1"],["int","i32"]]],["int","i32"]],["return",["intLit","i32","0"]],["skip"]],["seq",["load","__t0",["ptrAdd",["fieldAddr",["var","set",["ptr",["const",["struct","__sigset_t"]]]],"__sigset_t","__val"],["const",["int","u64"]],["binary","div",["cast",["int","u64"],["binary","div",["var","s",["int","u32"]],["cast",["int","u32"],["intLit","i32","8"]],["int","u32"]]],["intLit","u64","8"],["int","u64"]]],["const",["int","u64"]]],["return",["unary","logNot",["unary","logNot",["binary","bitAnd",["var","__t0",["const",["int","u64"]]],["binary","shl",["intLit","u64","1"],["binary","bitAnd",["cast",["int","u64"],["var","s",["int","u32"]]],["binary","sub",["binary","mul",["cast",["int","u64"],["intLit","i32","8"]],["intLit","u64","8"],["int","u64"]],["cast",["int","u64"],["intLit","i32","1"]],["int","u64"]],["int","u64"]],["int","u64"]],["int","u64"]],["int","i32"]],["int","i32"]]]]]]}]}"###

end Musl.All.Src__signal__sigismember
