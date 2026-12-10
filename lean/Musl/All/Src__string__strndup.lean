import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strndup.c` (`Musl.All.Src__string__strndup`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strndup

core_tu tu r###"{"tuId":"strndup.c","cFile":"strndup.c","includes":["<stdlib.h>","<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"malloc"],["ptr",["void"]],[["int","u64"]],false],[[null,"memcpy"],["ptr",["void"]],[["ptr",["void"]],["ptr",["const",["void"]]],["int","u64"]],false],[[null,"strnlen"],["int","u64"],[["ptr",["const",["int","i8"]]],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"strndup"],"retTy":["ptr",["int","i8"]],"params":[["s",["ptr",["const",["int","i8"]]]],["n",["int","u64"]]],"variadic":false,"locals":[["l",["int","u64"],false],["__t0",["int","u64"],false],["d",["ptr",["int","i8"]],false],["__t1",["ptr",["void"]],false],["__t2",["ptr",["void"]],false],["__t3",["int","i8"],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"strnlen"],["int","u64"],[["ptr",["const",["int","i8"]]],["int","u64"]],false],[["var","s",["ptr",["const",["int","i8"]]]],["var","n",["int","u64"]]]],["setLocal","l",["var","__t0",["int","u64"]]]],["seq",["seq",["call","__t1",["addrOfFn",[null,"malloc"],["ptr",["void"]],[["int","u64"]],false],[["binary","add",["var","l",["int","u64"]],["cast",["int","u64"],["intLit","i32","1"]],["int","u64"]]]],["setLocal","d",["cast",["ptr",["int","i8"]],["var","__t1",["ptr",["void"]]]]]],["seq",["ifElse",["unary","logNot",["var","d",["ptr",["int","i8"]]],["int","i32"]],["return",["nullPtr",["int","i8"]]],["skip"]],["seq",["call","__t2",["addrOfFn",[null,"memcpy"],["ptr",["void"]],[["ptr",["void"]],["ptr",["const",["void"]]],["int","u64"]],false],[["cast",["ptr",["void"]],["var","d",["ptr",["int","i8"]]]],["cast",["ptr",["const",["void"]]],["var","s",["ptr",["const",["int","i8"]]]]],["var","l",["int","u64"]]]],["seq",["seq",["setLocal","__t3",["cast",["int","i8"],["intLit","i32","0"]]],["store",["ptrAdd",["var","d",["ptr",["int","i8"]]],["int","i8"],["var","l",["int","u64"]]],["int","i8"],["var","__t3",["int","i8"]]]],["return",["var","d",["ptr",["int","i8"]]]]]]]]]}]}"###

end Musl.All.Src__string__strndup
