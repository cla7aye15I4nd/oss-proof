import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `memchr.c` (`Musl.All.Src__string__memchr`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__memchr

core_tu tu r###"{"tuId":"memchr.c","cFile":"memchr.c","includes":["<string.h>","<stdint.h>","<limits.h>"],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"memchr"],"retTy":["ptr",["void"]],"params":[["src",["ptr",["const",["void"]]]],["c",["int","i32"]],["n",["int","u64"]]],"variadic":false,"locals":[["s",["ptr",["const",["int","u8"]]],false],["__t0",["int","i32"],false],["__t1",["int","i32"],false],["__t2",["int","u8"],false],["__t3",["ptr",["const",["int","u8"]]],false],["__t4",["int","u64"],false],["__t5",["ptr",["void"]],false]],"body":["seq",["setLocal","s",["cast",["ptr",["const",["int","u8"]]],["var","src",["ptr",["const",["void"]]]]]],["seq",["seq",["setLocal","c",["cast",["int","i32"],["cast",["int","u8"],["var","c",["int","i32"]]]]],["setLocal","__t0",["var","c",["int","i32"]]]],["seq",["whileLoop",["intLit","i32","1"],["seq",["ifElse",["var","n",["int","u64"]],["seq",["load","__t2",["var","s",["ptr",["const",["int","u8"]]]],["const",["int","u8"]]],["setLocal","__t1",["unary","logNot",["unary","logNot",["binary","ne",["cast",["int","i32"],["var","__t2",["const",["int","u8"]]]],["var","c",["int","i32"]],["int","i32"]],["int","i32"]],["int","i32"]]]],["setLocal","__t1",["intLit","i32","0"]]],["seq",["ifElse",["unary","logNot",["var","__t1",["int","i32"]],["int","i32"]],["break"],["skip"]],["seq",["setLocal","__t3",["var","s",["ptr",["const",["int","u8"]]]]],["seq",["setLocal","s",["ptrAdd",["var","__t3",["ptr",["const",["int","u8"]]]],["const",["int","u8"]],["intLit","i64","1"]]],["seq",["setLocal","__t4",["var","n",["int","u64"]]],["setLocal","n",["binary","sub",["var","__t4",["int","u64"]],["intLit","u64","1"],["int","u64"]]]]]]]]],["seq",["ifElse",["var","n",["int","u64"]],["setLocal","__t5",["cast",["ptr",["void"]],["var","s",["ptr",["const",["int","u8"]]]]]],["setLocal","__t5",["nullPtr",["void"]]]],["return",["var","__t5",["ptr",["void"]]]]]]]]}]}"###

end Musl.All.Src__string__memchr
