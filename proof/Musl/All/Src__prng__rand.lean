import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `rand.c` (`Musl.All.Src__prng__rand`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__prng__rand

core_tu tu r###"{"tuId":"rand.c","cFile":"rand.c","includes":["<stdlib.h>","<stdint.h>"],"tags":[],"globals":[[["rand.c","seed"],["int","u64"],false,null]],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"srand"],"retTy":["void"],"params":[["s",["int","u32"]]],"variadic":false,"locals":[["__t0",["int","u64"],false]],"body":["seq",["setLocal","__t0",["cast",["int","u64"],["binary","sub",["var","s",["int","u32"]],["cast",["int","u32"],["intLit","i32","1"]],["int","u32"]]]],["store",["addrOfGlobal",["rand.c","seed"],["int","u64"]],["int","u64"],["var","__t0",["int","u64"]]]]},{"sym":[null,"rand"],"retTy":["int","i32"],"params":[],"variadic":false,"locals":[["__t0",["int","u64"],false],["__t1",["int","u64"],false],["__t2",["int","u64"],false]],"body":["seq",["seq",["load","__t0",["addrOfGlobal",["rand.c","seed"],["int","u64"]],["int","u64"]],["seq",["setLocal","__t1",["cast",["int","u64"],["binary","add",["binary","mul",["intLit","u64","6364136223846793005"],["cast",["int","u64"],["var","__t0",["int","u64"]]],["int","u64"]],["cast",["int","u64"],["intLit","i32","1"]],["int","u64"]]]],["store",["addrOfGlobal",["rand.c","seed"],["int","u64"]],["int","u64"],["var","__t1",["int","u64"]]]]],["seq",["load","__t2",["addrOfGlobal",["rand.c","seed"],["int","u64"]],["int","u64"]],["return",["cast",["int","i32"],["binary","shr",["var","__t2",["int","u64"]],["intLit","i32","33"],["int","u64"]]]]]]}]}"###

end Musl.All.Src__prng__rand
