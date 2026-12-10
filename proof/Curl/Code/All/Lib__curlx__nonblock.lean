import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `nonblock.c` (`Curl.Code.All.Lib__curlx__nonblock`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Lib__curlx__nonblock

core_tu tu r###"{"tuId":"nonblock.c","cFile":"nonblock.c","includes":["\"curl_setup.h\"","<sys/ioctl.h>","<fcntl.h>","\"curlx/nonblock.h\""],"tags":[],"globals":[],"extProtos":[[[null,"fcntl"],["int","i32"],[["int","i32"],["int","i32"]],true]],"constAsserts":[],"fns":[{"sym":[null,"curlx_nonblock"],"retTy":["int","i32"],"params":[["sockfd",["int","i32"]],["nonblock",["int","i32"]]],"variadic":false,"locals":[["flags",["int","i32"],false],["__t0",["int","i32"],false],["__t1",["int","i32"],false],["__t2",["int","i32"],false],["__t3",["int","i32"],false],["__t4",["int","i32"],false]],"body":["seq",["seq",["call","__t0",["addrOfFn",[null,"fcntl"],["int","i32"],[["int","i32"],["int","i32"]],true],[["var","sockfd",["int","i32"]],["intLit","i32","3"],["intLit","i32","0"]]],["seq",["setLocal","flags",["var","__t0",["int","i32"]]],["setLocal","__t1",["var","flags",["int","i32"]]]]],["seq",["ifElse",["binary","lt",["var","flags",["int","i32"]],["intLit","i32","0"],["int","i32"]],["return",["unary","neg",["intLit","i32","1"],["int","i32"]]],["skip"]],["seq",["ifElse",["binary","eq",["unary","logNot",["unary","logNot",["binary","bitAnd",["var","flags",["int","i32"]],["intLit","i32","2048"],["int","i32"]],["int","i32"]],["int","i32"]],["unary","logNot",["unary","logNot",["var","nonblock",["int","i32"]],["int","i32"]],["int","i32"]],["int","i32"]],["return",["intLit","i32","0"]],["skip"]],["seq",["ifElse",["var","nonblock",["int","i32"]],["seq",["setLocal","flags",["binary","bitOr",["var","flags",["int","i32"]],["intLit","i32","2048"],["int","i32"]]],["setLocal","__t2",["var","flags",["int","i32"]]]],["seq",["setLocal","flags",["binary","bitAnd",["var","flags",["int","i32"]],["unary","bitNot",["intLit","i32","2048"],["int","i32"]],["int","i32"]]],["setLocal","__t3",["var","flags",["int","i32"]]]]],["seq",["call","__t4",["addrOfFn",[null,"fcntl"],["int","i32"],[["int","i32"],["int","i32"]],true],[["var","sockfd",["int","i32"]],["intLit","i32","4"],["var","flags",["int","i32"]]]],["return",["var","__t4",["int","i32"]]]]]]]]}]}"###

end Curl.Code.All.Lib__curlx__nonblock
