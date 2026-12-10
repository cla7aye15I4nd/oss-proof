import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `inet_addr.c` (`Musl.All.Src__network__inet_addr`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__network__inet_addr

core_tu tu r###"{"tuId":"inet_addr.c","cFile":"inet_addr.c","includes":["<sys/socket.h>","<netinet/in.h>","<arpa/inet.h>"],"tags":[{"tag":"in_addr","isUnion":false,"size":4,"align":4,"fields":[["s_addr",0,["int","u32"],null]]}],"globals":[],"extProtos":[[[null,"__inet_aton"],["int","i32"],[["ptr",["const",["int","i8"]]],["ptr",["struct","in_addr"]]],false]],"constAsserts":[],"fns":[{"sym":[null,"inet_addr"],"retTy":["int","u32"],"params":[["p",["ptr",["const",["int","i8"]]]]],"variadic":false,"locals":[["a",["struct","in_addr"],true],["__t0",["int","i32"],false],["__t1",["int","u32"],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"__inet_aton"],["int","i32"],[["ptr",["const",["int","i8"]]],["ptr",["struct","in_addr"]]],false],[["var","p",["ptr",["const",["int","i8"]]]],["addrOfLocal","a",["struct","in_addr"]]]],["ifElse",["unary","logNot",["var","__t0",["int","i32"]],["int","i32"]],["return",["cast",["int","u32"],["unary","neg",["intLit","i32","1"],["int","i32"]]]],["skip"]]],["seq",["load","__t1",["fieldAddr",["addrOfLocal","a",["struct","in_addr"]],"in_addr","s_addr"],["int","u32"]],["return",["var","__t1",["int","u32"]]]]]}]}"###

end Musl.All.Src__network__inet_addr
