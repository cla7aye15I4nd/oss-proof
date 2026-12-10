import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `strsep.c` (`Musl.All.Src__string__strsep`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__strsep

core_tu tu r###"{"tuId":"strsep.c","cFile":"strsep.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"strcspn"],["int","u64"],[["ptr",["const",["int","i8"]]],["ptr",["const",["int","i8"]]]],false]],"constAsserts":[],"fns":[{"sym":[null,"strsep"],"retTy":["ptr",["int","i8"]],"params":[["str",["ptr",["ptr",["int","i8"]]]],["sep",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["s",["ptr",["int","i8"]],false],["__t0",["ptr",["int","i8"]],false],["end",["ptr",["int","i8"]],false],["__t1",["int","u64"],false],["__t2",["ptr",["int","i8"]],false],["__t3",["int","i8"],false],["__t4",["ptr",["int","i8"]],false],["__t5",["int","i8"],false],["__t6",["ptr",["int","i8"]],false],["__t7",["ptr",["int","i8"]],false]],"body":["seq",["seq",["load","__t0",["var","str",["ptr",["ptr",["int","i8"]]]],["ptr",["int","i8"]]],["setLocal","s",["var","__t0",["ptr",["int","i8"]]]]],["seq",["ifElse",["unary","logNot",["var","s",["ptr",["int","i8"]]],["int","i32"]],["return",["nullPtr",["int","i8"]]],["skip"]],["seq",["seq",["call","__t1",["addrOfFn",[null,"strcspn"],["int","u64"],[["ptr",["const",["int","i8"]]],["ptr",["const",["int","i8"]]]],false],[["var","s",["ptr",["int","i8"]]],["var","sep",["ptr",["const",["int","i8"]]]]]],["seq",["setLocal","end",["ptrAdd",["var","s",["ptr",["int","i8"]]],["int","i8"],["var","__t1",["int","u64"]]]],["setLocal","__t2",["var","end",["ptr",["int","i8"]]]]]],["seq",["seq",["load","__t3",["var","end",["ptr",["int","i8"]]],["int","i8"]],["ifElse",["var","__t3",["int","i8"]],["seq",["setLocal","__t4",["var","end",["ptr",["int","i8"]]]],["seq",["setLocal","end",["ptrAdd",["var","__t4",["ptr",["int","i8"]]],["int","i8"],["intLit","i64","1"]]],["seq",["setLocal","__t5",["cast",["int","i8"],["intLit","i32","0"]]],["store",["var","__t4",["ptr",["int","i8"]]],["int","i8"],["var","__t5",["int","i8"]]]]]],["seq",["setLocal","end",["nullPtr",["int","i8"]]],["setLocal","__t6",["var","end",["ptr",["int","i8"]]]]]]],["seq",["seq",["setLocal","__t7",["var","end",["ptr",["int","i8"]]]],["store",["var","str",["ptr",["ptr",["int","i8"]]]],["ptr",["int","i8"]],["var","__t7",["ptr",["int","i8"]]]]],["return",["var","s",["ptr",["int","i8"]]]]]]]]]}]}"###

end Musl.All.Src__string__strsep
