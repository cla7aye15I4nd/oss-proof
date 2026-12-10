import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `ofl.c` (`Musl.All.Src__stdio__ofl`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__stdio__ofl

core_tu tu r###"{"tuId":"ofl.c","cFile":"ofl.c","includes":["\"stdio_impl.h\"","\"lock.h\"","\"fork_impl.h\""],"tags":[],"globals":[[["ofl.c","ofl_head"],["ptr",["struct","_IO_FILE"]],false,null],[["ofl.c","ofl_lock"],["array",["int","i32"],1],false,null],[[null,"__stdio_ofl_lockptr"],["const",["ptr",["int","i32"]]],true,["expr",["addrOfGlobal",["ofl.c","ofl_lock"],["array",["int","i32"],1]]]]],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"__ofl_lock"],"retTy":["ptr",["ptr",["struct","_IO_FILE"]]],"params":[],"variadic":false,"locals":[],"body":["return",["addrOfGlobal",["ofl.c","ofl_head"],["ptr",["struct","_IO_FILE"]]]]},{"sym":[null,"__ofl_unlock"],"retTy":["void"],"params":[],"variadic":false,"locals":[],"body":["skip"]}]}"###

end Musl.All.Src__stdio__ofl
