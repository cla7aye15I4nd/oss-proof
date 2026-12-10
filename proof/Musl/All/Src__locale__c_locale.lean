import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `c_locale.c` (`Musl.All.Src__locale__c_locale`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__locale__c_locale

core_tu tu r###"{"tuId":"c_locale.c","cFile":"c_locale.c","includes":["\"locale_impl.h\"","<stdint.h>"],"tags":[{"tag":"__locale_map","isUnion":false,"size":48,"align":8,"fields":[["map",0,["ptr",["const",["void"]]],null],["map_size",8,["int","u64"],null],["name",16,["array",["int","i8"],24],null],["next",40,["ptr",["const",["struct","__locale_map"]]],null]]},{"tag":"__musl_locale_struct","isUnion":false,"size":48,"align":8,"fields":[["cat",0,["array",["ptr",["const",["struct","__locale_map"]]],6],null]]}],"globals":[[["c_locale.c","empty_mo"],["array",["const",["int","u32"]],5],true,["list",[["expr",["intLit","u32","2500072158"]],["expr",["intLit","u32","0"]],["expr",["intLit","u32","4294967295"]],["expr",["intLit","u32","4294967295"]],["expr",["intLit","u32","4294967295"]]]]],[[null,"__c_dot_utf8"],["const",["struct","__locale_map"]],true,["list",[["expr",["cast",["ptr",["const",["void"]]],["addrOfGlobal",["c_locale.c","empty_mo"],["array",["const",["int","u32"]],5]]]],["expr",["intLit","u64","20"]],["expr",["strLit",[67,46,85,84,70,45,56]]],["zero"]]]],[[null,"__c_locale"],["const",["struct","__musl_locale_struct"]],true,["list",[["zero"]]]],[[null,"__c_dot_utf8_locale"],["const",["struct","__musl_locale_struct"]],true,["list",[["list",[["expr",["addrOfGlobal",[null,"__c_dot_utf8"],["const",["struct","__locale_map"]]]]]]]]]],"extProtos":[],"constAsserts":[],"fns":[]}"###

end Musl.All.Src__locale__c_locale
