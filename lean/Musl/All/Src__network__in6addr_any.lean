import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `in6addr_any.c` (`Musl.All.Src__network__in6addr_any`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__network__in6addr_any

core_tu tu r###"{"tuId":"in6addr_any.c","cFile":"in6addr_any.c","includes":["<netinet/in.h>"],"tags":[{"tag":"__anon_in_h_24_2","isUnion":true,"size":16,"align":4,"fields":[["__s6_addr",0,["array",["int","u8"],16],null],["__s6_addr16",0,["array",["int","u16"],8],null],["__s6_addr32",0,["array",["int","u32"],4],null]]},{"tag":"in6_addr","isUnion":false,"size":16,"align":4,"fields":[["__in6_union",0,["union","__anon_in_h_24_2"],null]]}],"globals":[[[null,"in6addr_any"],["const",["struct","in6_addr"]],true,["list",[["zero"]]]]],"extProtos":[],"constAsserts":[],"fns":[]}"###

end Musl.All.Src__network__in6addr_any
