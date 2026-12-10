import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strdup.c` (`Musl.All.Src__string__strdup`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strdup

core_tu tu r###"{"tuId":"strdup.c","cFile":"strdup.c","includes":["<stdlib.h>","<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"malloc"],["ptr",["void"]],[["int","u64"]],false],[[null,"memcpy"],["ptr",["void"]],[["ptr",["void"]],["ptr",["const",["void"]]],["int","u64"]],false],[[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false]],"constAsserts":[],"fns":[{"sym":[null,"strdup"],"retTy":["ptr",["int","i8"]],"params":[["s",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["l",["int","u64"],false],["__t0",["int","u64"],false],["d",["ptr",["int","i8"]],false],["__t1",["ptr",["void"]],false],["__t2",["ptr",["void"]],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false],[["var","s",["ptr",["const",["int","i8"]]]]]],["setLocal","l",["var","__t0",["int","u64"]]]],["seq",["seq",["call","__t1",["addrOfFn",[null,"malloc"],["ptr",["void"]],[["int","u64"]],false],[["binary","add",["var","l",["int","u64"]],["cast",["int","u64"],["intLit","i32","1"]],["int","u64"]]]],["setLocal","d",["cast",["ptr",["int","i8"]],["var","__t1",["ptr",["void"]]]]]],["seq",["ifElse",["unary","logNot",["var","d",["ptr",["int","i8"]]],["int","i32"]],["return",["nullPtr",["int","i8"]]],["skip"]],["seq",["call","__t2",["addrOfFn",[null,"memcpy"],["ptr",["void"]],[["ptr",["void"]],["ptr",["const",["void"]]],["int","u64"]],false],[["cast",["ptr",["void"]],["var","d",["ptr",["int","i8"]]]],["cast",["ptr",["const",["void"]]],["var","s",["ptr",["const",["int","i8"]]]]],["binary","add",["var","l",["int","u64"]],["cast",["int","u64"],["intLit","i32","1"]],["int","u64"]]]],["return",["cast",["ptr",["int","i8"]],["var","__t2",["ptr",["void"]]]]]]]]]}]}"###

end Musl.All.Src__string__strdup
