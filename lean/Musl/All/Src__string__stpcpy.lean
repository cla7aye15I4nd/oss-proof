import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `stpcpy.c` (`Musl.All.Src__string__stpcpy`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__stpcpy

core_tu tu r###"{"tuId":"stpcpy.c","cFile":"stpcpy.c","includes":["<string.h>","<stdint.h>","<limits.h>"],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"__stpcpy"],"retTy":["ptr",["int","i8"]],"params":[["d",["ptr",["int","i8"]]],["s",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["__t0",["int","i8"],false],["__t1",["int","i8"],false],["__t2",["ptr",["const",["int","i8"]]],false],["__t3",["ptr",["int","i8"]],false]],"body":["seq",["whileLoop",["intLit","i32","1"],["seq",["load","__t0",["var","s",["ptr",["const",["int","i8"]]]],["const",["int","i8"]]],["seq",["setLocal","__t1",["var","__t0",["const",["int","i8"]]]],["seq",["store",["var","d",["ptr",["int","i8"]]],["int","i8"],["var","__t1",["int","i8"]]],["seq",["ifElse",["unary","logNot",["var","__t1",["int","i8"]],["int","i32"]],["break"],["skip"]],["seq",["setLocal","__t2",["var","s",["ptr",["const",["int","i8"]]]]],["seq",["setLocal","s",["ptrAdd",["var","__t2",["ptr",["const",["int","i8"]]]],["const",["int","i8"]],["intLit","i64","1"]]],["seq",["setLocal","__t3",["var","d",["ptr",["int","i8"]]]],["setLocal","d",["ptrAdd",["var","__t3",["ptr",["int","i8"]]],["int","i8"],["intLit","i64","1"]]]]]]]]]]],["return",["var","d",["ptr",["int","i8"]]]]]},{"sym":[null,"stpcpy"],"retTy":["ptr",["int","i8"]],"params":[["d",["ptr",["int","i8"]]],["s",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["__t0",["int","i8"],false],["__t1",["int","i8"],false],["__t2",["ptr",["const",["int","i8"]]],false],["__t3",["ptr",["int","i8"]],false]],"body":["seq",["whileLoop",["intLit","i32","1"],["seq",["load","__t0",["var","s",["ptr",["const",["int","i8"]]]],["const",["int","i8"]]],["seq",["setLocal","__t1",["var","__t0",["const",["int","i8"]]]],["seq",["store",["var","d",["ptr",["int","i8"]]],["int","i8"],["var","__t1",["int","i8"]]],["seq",["ifElse",["unary","logNot",["var","__t1",["int","i8"]],["int","i32"]],["break"],["skip"]],["seq",["setLocal","__t2",["var","s",["ptr",["const",["int","i8"]]]]],["seq",["setLocal","s",["ptrAdd",["var","__t2",["ptr",["const",["int","i8"]]]],["const",["int","i8"]],["intLit","i64","1"]]],["seq",["setLocal","__t3",["var","d",["ptr",["int","i8"]]]],["setLocal","d",["ptrAdd",["var","__t3",["ptr",["int","i8"]]],["int","i8"],["intLit","i64","1"]]]]]]]]]]],["return",["var","d",["ptr",["int","i8"]]]]]}]}"###

end Musl.All.Src__string__stpcpy
