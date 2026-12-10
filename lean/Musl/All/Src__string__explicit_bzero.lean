import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `explicit_bzero.c` (`Musl.All.Src__string__explicit_bzero`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__string__explicit_bzero

core_tu tu r###"{"tuId":"explicit_bzero.c","cFile":"explicit_bzero.c","includes":["<string.h>"],"tags":[],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":[null,"explicit_bzero"],"retTy":["void"],"params":[["d",["ptr",["void"]]],["n",["int","u64"]]],"variadic":false,"locals":[["__t0",["ptr",["void"]],false],["__t1",["ptr",["void"]],false]],"body":["seq",["call","__t0",["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["var","d",["ptr",["void"]]],["intLit","i32","0"],["var","n",["int","u64"]]]],["seq",["setLocal","d",["var","__t0",["ptr",["void"]]]],["setLocal","__t1",["var","d",["ptr",["void"]]]]]]}]}"###

end Musl.All.Src__string__explicit_bzero
