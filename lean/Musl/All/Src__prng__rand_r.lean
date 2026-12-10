import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `rand_r.c` (`Musl.All.Src__prng__rand_r`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__prng__rand_r

core_tu tu r###"{"tuId":"rand_r.c","cFile":"rand_r.c","includes":["<stdlib.h>"],"tags":[],"globals":[],"extProtos":[],"constAsserts":[],"fns":[{"sym":["rand_r.c","temper"],"retTy":["int","u32"],"params":[["x",["int","u32"]]],"variadic":false,"locals":[["__t0",["int","u32"],false],["__t1",["int","u32"],false],["__t2",["int","u32"],false],["__t3",["int","u32"],false]],"body":["seq",["seq",["setLocal","x",["binary","bitXor",["var","x",["int","u32"]],["binary","shr",["var","x",["int","u32"]],["intLit","i32","11"],["int","u32"]],["int","u32"]]],["setLocal","__t0",["var","x",["int","u32"]]]],["seq",["seq",["setLocal","x",["binary","bitXor",["var","x",["int","u32"]],["binary","bitAnd",["binary","shl",["var","x",["int","u32"]],["intLit","i32","7"],["int","u32"]],["intLit","u32","2636928640"],["int","u32"]],["int","u32"]]],["setLocal","__t1",["var","x",["int","u32"]]]],["seq",["seq",["setLocal","x",["binary","bitXor",["var","x",["int","u32"]],["binary","bitAnd",["binary","shl",["var","x",["int","u32"]],["intLit","i32","15"],["int","u32"]],["intLit","u32","4022730752"],["int","u32"]],["int","u32"]]],["setLocal","__t2",["var","x",["int","u32"]]]],["seq",["seq",["setLocal","x",["binary","bitXor",["var","x",["int","u32"]],["binary","shr",["var","x",["int","u32"]],["intLit","i32","18"],["int","u32"]],["int","u32"]]],["setLocal","__t3",["var","x",["int","u32"]]]],["return",["var","x",["int","u32"]]]]]]]},{"sym":[null,"rand_r"],"retTy":["int","i32"],"params":[["seed",["ptr",["int","u32"]]]],"variadic":false,"locals":[["__t0",["int","u32"],false],["__t1",["int","u32"],false],["__t2",["int","u32"],false]],"body":["seq",["load","__t0",["var","seed",["ptr",["int","u32"]]],["int","u32"]],["seq",["setLocal","__t1",["binary","add",["binary","mul",["var","__t0",["int","u32"]],["cast",["int","u32"],["intLit","i32","1103515245"]],["int","u32"]],["cast",["int","u32"],["intLit","i32","12345"]],["int","u32"]]],["seq",["store",["var","seed",["ptr",["int","u32"]]],["int","u32"],["var","__t1",["int","u32"]]],["seq",["call","__t2",["addrOfFn",["rand_r.c","temper"],["int","u32"],[["int","u32"]],false],[["var","__t1",["int","u32"]]]],["return",["cast",["int","i32"],["binary","div",["var","__t2",["int","u32"]],["cast",["int","u32"],["intLit","i32","2"]],["int","u32"]]]]]]]]}]}"###

end Musl.All.Src__prng__rand_r
