import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `ntohs.c` (`Musl.All.Src__network__ntohs`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__network__ntohs

core_tu tu r###"{"tuId":"ntohs.c","cFile":"ntohs.c","includes":["<netinet/in.h>","<byteswap.h>"],"tags":[{"tag":"__anon_ntohs_c_6_2","isUnion":true,"size":4,"align":4,"fields":[["i",0,["int","i32"],null],["c",0,["int","i8"],null]]}],"globals":[],"extProtos":[[[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false]],"constAsserts":[],"fns":[{"sym":["ntohs.c","__bswap_16"],"retTy":["int","u16"],"params":[["__x",["int","u16"]]],"variadic":false,"locals":[],"body":["return",["cast",["int","u16"],["binary","bitOr",["binary","shl",["cast",["int","i32"],["var","__x",["int","u16"]]],["intLit","i32","8"],["int","i32"]],["binary","shr",["cast",["int","i32"],["var","__x",["int","u16"]]],["intLit","i32","8"],["int","i32"]],["int","i32"]]]]},{"sym":[null,"ntohs"],"retTy":["int","u16"],"params":[["n",["int","u16"]]],"variadic":false,"locals":[["u",["union","__anon_ntohs_c_6_2"],true],["__t0",["int","i8"],false],["__t1",["int","u16"],false],["__t2",["int","i32"],false]],"body":["seq",["seq",["call",null,["addrOfFn",[null,"memset"],["ptr",["void"]],[["ptr",["void"]],["int","i32"],["int","u64"]],false],[["cast",["ptr",["void"]],["addrOfLocal","u",["union","__anon_ntohs_c_6_2"]]],["intLit","i32","0"],["intLit","u64","4"]]],["store",["fieldAddr",["addrOfLocal","u",["union","__anon_ntohs_c_6_2"]],"__anon_ntohs_c_6_2","i"],["int","i32"],["intLit","i32","1"]]],["seq",["load","__t0",["fieldAddr",["addrOfLocal","u",["union","__anon_ntohs_c_6_2"]],"__anon_ntohs_c_6_2","c"],["int","i8"]],["seq",["ifElse",["cast",["int","i32"],["var","__t0",["int","i8"]]],["seq",["call","__t1",["addrOfFn",["ntohs.c","__bswap_16"],["int","u16"],[["int","u16"]],false],[["var","n",["int","u16"]]]],["setLocal","__t2",["cast",["int","i32"],["var","__t1",["int","u16"]]]]],["setLocal","__t2",["cast",["int","i32"],["var","n",["int","u16"]]]]],["return",["cast",["int","u16"],["var","__t2",["int","i32"]]]]]]]}]}"###

end Musl.All.Src__network__ntohs
