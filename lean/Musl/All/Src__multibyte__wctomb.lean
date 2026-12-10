import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `wctomb.c` (`Musl.All.Src__multibyte__wctomb`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__multibyte__wctomb

core_tu tu r###"{"tuId":"wctomb.c","cFile":"wctomb.c","includes":["<stdlib.h>","<wchar.h>"],"tags":[],"globals":[],"extProtos":[[[null,"wcrtomb"],["int","u64"],[["ptr",["int","i8"]],["int","i32"],["ptr",["struct","__mbstate_t"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"wctomb"],"retTy":["int","i32"],"params":[["s",["ptr",["int","i8"]]],["wc",["int","i32"]]],"variadic":false,"locals":[["__t0",["int","u64"],false]],"body":["seq",["ifElse",["unary","logNot",["var","s",["ptr",["int","i8"]]],["int","i32"]],["return",["intLit","i32","0"]],["skip"]],["seq",["call","__t0",["addrOfFn",[null,"wcrtomb"],["int","u64"],[["ptr",["int","i8"]],["int","i32"],["ptr",["struct","__mbstate_t"]]],false],[["var","s",["ptr",["int","i8"]]],["var","wc",["int","i32"]],["nullPtr",["struct","__mbstate_t"]]]],["return",["cast",["int","i32"],["var","__t0",["int","u64"]]]]]]}]}"###

end Musl.All.Src__multibyte__wctomb
