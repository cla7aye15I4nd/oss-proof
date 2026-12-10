import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strlcat.c` (`Musl.All.Src__string__strlcat`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strlcat

core_tu tu r###"{"tuId":"strlcat.c","cFile":"strlcat.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"strlcpy"],["int","u64"],[["ptr",["int","i8"]],["ptr",["const",["int","i8"]]],["int","u64"]],false],[[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false],[[null,"strnlen"],["int","u64"],[["ptr",["const",["int","i8"]]],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"strlcat"],"retTy":["int","u64"],"params":[["d",["ptr",["int","i8"]]],["s",["ptr",["const",["int","i8"]]]],["n",["int","u64"]]],"variadic":false,"locals":[["l",["int","u64"],false],["__t0",["int","u64"],false],["__t1",["int","u64"],false],["__t2",["int","u64"],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"strnlen"],["int","u64"],[["ptr",["const",["int","i8"]]],["int","u64"]],false],[["var","d",["ptr",["int","i8"]]],["var","n",["int","u64"]]]],["setLocal","l",["var","__t0",["int","u64"]]]],["seq",["ifElse",["binary","eq",["var","l",["int","u64"]],["var","n",["int","u64"]],["int","i32"]],["seq",["call","__t1",["addrOfFn",[null,"strlen"],["int","u64"],[["ptr",["const",["int","i8"]]]],false],[["var","s",["ptr",["const",["int","i8"]]]]]],["return",["binary","add",["var","l",["int","u64"]],["var","__t1",["int","u64"]],["int","u64"]]]],["skip"]],["seq",["call","__t2",["addrOfFn",[null,"strlcpy"],["int","u64"],[["ptr",["int","i8"]],["ptr",["const",["int","i8"]]],["int","u64"]],false],[["ptrAdd",["var","d",["ptr",["int","i8"]]],["int","i8"],["var","l",["int","u64"]]],["var","s",["ptr",["const",["int","i8"]]]],["binary","sub",["var","n",["int","u64"]],["var","l",["int","u64"]],["int","u64"]]]],["return",["binary","add",["var","l",["int","u64"]],["var","__t2",["int","u64"]],["int","u64"]]]]]]}]}"###

end Musl.All.Src__string__strlcat
