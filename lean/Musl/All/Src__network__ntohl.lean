import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `ntohl.c` (`Musl.All.Src__network__ntohl`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__network__ntohl

core_tu tu r###"{"tuId":"ntohl.c","cFile":"ntohl.c","includes":["<netinet/in.h>","<byteswap.h>"],"tags":[{"tag":"__anon_ntohl_c_6_2","isUnion":true,"size":4,"align":4,"fields":[["i",0,["int","i32"],null],["c",0,["int","i8"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":["ntohl.c","__bswap_32"],"retTy":["int","u32"],"params":[["__x",["int","u32"]]],"variadic":false,"locals":[],"body":["return",["binary","bitOr",["binary","bitOr",["binary","bitOr",["binary","shr",["var","__x",["int","u32"]],["intLit","i32","24"],["int","u32"]],["binary","bitAnd",["binary","shr",["var","__x",["int","u32"]],["intLit","i32","8"],["int","u32"]],["cast",["int","u32"],["intLit","i32","65280"]],["int","u32"]],["int","u32"]],["binary","bitAnd",["binary","shl",["var","__x",["int","u32"]],["intLit","i32","8"],["int","u32"]],["cast",["int","u32"],["intLit","i32","16711680"]],["int","u32"]],["int","u32"]],["binary","shl",["var","__x",["int","u32"]],["intLit","i32","24"],["int","u32"]],["int","u32"]]]},{"sym":[null,"ntohl"],"retTy":["int","u32"],"params":[["n",["int","u32"]]],"variadic":false,"locals":[["u",["union","__anon_ntohl_c_6_2"],true],["__t0",["int","i8"],false],["__t1",["int","u32"],false],["__t2",["int","u32"],false]],"body":["seq",["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","u",["union","__anon_ntohl_c_6_2"]]],["intLit","i32","0"],["intLit","u64","4"]]],["store",["fieldAddr",["addrOfLocal","u",["union","__anon_ntohl_c_6_2"]],"__anon_ntohl_c_6_2","i"],["int","i32"],["intLit","i32","1"]]],["seq",["load","__t0",["fieldAddr",["addrOfLocal","u",["union","__anon_ntohl_c_6_2"]],"__anon_ntohl_c_6_2","c"],["int","i8"]],["seq",["ifElse",["cast",["int","i32"],["var","__t0",["int","i8"]]],["seq",["call","__t1",["addrOfFn",["ntohl.c","__bswap_32"],["int","u32"],[["int","u32"]],false],[["var","n",["int","u32"]]]],["setLocal","__t2",["var","__t1",["int","u32"]]]],["setLocal","__t2",["var","n",["int","u32"]]]],["return",["var","__t2",["int","u32"]]]]]]}]}"###

end Musl.All.Src__network__ntohl
