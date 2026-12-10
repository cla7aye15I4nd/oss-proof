import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `tool_cb_soc.c` (`Curl.Code.All.Src__tool_cb_soc`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Curl.Code.All.Src__tool_cb_soc

core_tu tu r###"{"tuId":"tool_cb_soc.c","cFile":"tool_cb_soc.c","includes":["\"tool_setup.h\"","<netinet/in.h>","\"tool_cb_soc.h\""],"tags":[{"tag":"curl_sockaddr","isUnion":false,"size":32,"align":4,"fields":[["family",0,["int","i32"],null],["socktype",4,["int","i32"],null],["protocol",8,["int","i32"],null],["addrlen",12,["int","u32"],null],["addr",16,["struct","sockaddr"],null]]},{"tag":"sockaddr","isUnion":false,"size":16,"align":2,"fields":[["sa_family",0,["int","u16"],null],["sa_data",2,["array",["int","i8"],14],null]]}],"globals":[],"extProtos":[[[null,"socket"],["int","i32"],[["int","i32"],["int","i32"],["int","i32"]],false]],"constAsserts":[],"fns":[{"sym":[null,"tool_socket_open_mptcp_cb"],"retTy":["int","i32"],"params":[["clientp",["ptr",["void"]]],["purpose",["int","u32"]],["addr",["ptr",["struct","curl_sockaddr"]]]],"variadic":false,"locals":[["protocol",["int","i32"],false],["__t0",["int","i32"],false],["__t1",["ptr",["void"]],false],["__t2",["int","u32"],false],["__t3",["int","i32"],false],["__t4",["int","i32"],false],["__t5",["int","i32"],false],["__t6",["int","i32"],false]],"body":["seq",["seq",["load","__t0",["fieldAddr",["var","addr",["ptr",["struct","curl_sockaddr"]]],"curl_sockaddr","protocol"],["int","i32"]],["setLocal","protocol",["var","__t0",["int","i32"]]]],["seq",["setLocal","__t1",["var","clientp",["ptr",["void"]]]],["seq",["setLocal","__t2",["var","purpose",["int","u32"]]],["seq",["ifElse",["binary","eq",["var","protocol",["int","i32"]],["intLit","i32","6"],["int","i32"]],["seq",["setLocal","protocol",["intLit","i32","262"]],["setLocal","__t3",["var","protocol",["int","i32"]]]],["skip"]],["seq",["load","__t4",["fieldAddr",["var","addr",["ptr",["struct","curl_sockaddr"]]],"curl_sockaddr","family"],["int","i32"]],["seq",["load","__t5",["fieldAddr",["var","addr",["ptr",["struct","curl_sockaddr"]]],"curl_sockaddr","socktype"],["int","i32"]],["seq",["call","__t6",["addrOfFn",[null,"socket"],["int","i32"],[["int","i32"],["int","i32"],["int","i32"]],false],[["var","__t4",["int","i32"]],["var","__t5",["int","i32"]],["var","protocol",["int","i32"]]]],["return",["var","__t6",["int","i32"]]]]]]]]]]}]}"###

end Curl.Code.All.Src__tool_cb_soc
