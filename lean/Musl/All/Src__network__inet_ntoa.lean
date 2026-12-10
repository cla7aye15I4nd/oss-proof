import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `inet_ntoa.c` (`Musl.All.Src__network__inet_ntoa`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__network__inet_ntoa

core_tu tu r###"{"tuId":"inet_ntoa.c","cFile":"inet_ntoa.c","includes":["<arpa/inet.h>","<stdio.h>"],"tags":[{"tag":"in_addr","isUnion":false,"size":4,"align":4,"fields":[["s_addr",0,["int","u32"],null]]}],"globals":[[["inet_ntoa.c","__static_inet_ntoa_buf_0"],["array",["int","i8"],16],false,null]],"extProtos":[[[null,"snprintf"],["int","i32"],[["ptr",["int","i8"]],["int","u64"],["ptr",["const",["int","i8"]]]],true]],"constAsserts":[],"fns":[{"sym":[null,"inet_ntoa"],"retTy":["ptr",["int","i8"]],"params":[["__param_in",["struct","in_addr"]]],"variadic":false,"locals":[["in",["struct","in_addr"],true],["a",["ptr",["int","u8"]],false],["__t0",["int","u8"],false],["__t1",["int","u8"],false],["__t2",["int","u8"],false],["__t3",["int","u8"],false],["__t4",["int","i32"],false]],"body":["seq",["store",["addrOfLocal","in",["struct","in_addr"]],["struct","in_addr"],["var","__param_in",["struct","in_addr"]]],["seq",["setLocal","a",["cast",["ptr",["int","u8"]],["cast",["ptr",["void"]],["addrOfLocal","in",["struct","in_addr"]]]]],["seq",["seq",["load","__t0",["ptrAdd",["var","a",["ptr",["int","u8"]]],["int","u8"],["intLit","i32","0"]],["int","u8"]],["seq",["load","__t1",["ptrAdd",["var","a",["ptr",["int","u8"]]],["int","u8"],["intLit","i32","1"]],["int","u8"]],["seq",["load","__t2",["ptrAdd",["var","a",["ptr",["int","u8"]]],["int","u8"],["intLit","i32","2"]],["int","u8"]],["seq",["load","__t3",["ptrAdd",["var","a",["ptr",["int","u8"]]],["int","u8"],["intLit","i32","3"]],["int","u8"]],["call","__t4",["addrOfFn",[null,"snprintf"],["int","i32"],[["ptr",["int","i8"]],["int","u64"],["ptr",["const",["int","i8"]]]],true],[["addrOfGlobal",["inet_ntoa.c","__static_inet_ntoa_buf_0"],["array",["int","i8"],16]],["intLit","u64","16"],["strLit",[37,100,46,37,100,46,37,100,46,37,100]],["cast",["int","i32"],["var","__t0",["int","u8"]]],["cast",["int","i32"],["var","__t1",["int","u8"]]],["cast",["int","i32"],["var","__t2",["int","u8"]]],["cast",["int","i32"],["var","__t3",["int","u8"]]]]]]]]],["return",["addrOfGlobal",["inet_ntoa.c","__static_inet_ntoa_buf_0"],["array",["int","i8"],16]]]]]]}]}"###

end Musl.All.Src__network__inet_ntoa
