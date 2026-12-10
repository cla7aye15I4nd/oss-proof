import Core
import CoreLoader

/-!
# Auto-translated Core-IR unit: `localeconv.c` (`Musl.All.Src__locale__localeconv`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`.
-/

namespace Musl.All.Src__locale__localeconv

core_tu tu r###"{"tuId":"localeconv.c","cFile":"localeconv.c","includes":["<locale.h>","<limits.h>"],"tags":[{"tag":"lconv","isUnion":false,"size":96,"align":8,"fields":[["decimal_point",0,["ptr",["int","i8"]],null],["thousands_sep",8,["ptr",["int","i8"]],null],["grouping",16,["ptr",["int","i8"]],null],["int_curr_symbol",24,["ptr",["int","i8"]],null],["currency_symbol",32,["ptr",["int","i8"]],null],["mon_decimal_point",40,["ptr",["int","i8"]],null],["mon_thousands_sep",48,["ptr",["int","i8"]],null],["mon_grouping",56,["ptr",["int","i8"]],null],["positive_sign",64,["ptr",["int","i8"]],null],["negative_sign",72,["ptr",["int","i8"]],null],["int_frac_digits",80,["int","i8"],null],["frac_digits",81,["int","i8"],null],["p_cs_precedes",82,["int","i8"],null],["p_sep_by_space",83,["int","i8"],null],["n_cs_precedes",84,["int","i8"],null],["n_sep_by_space",85,["int","i8"],null],["p_sign_posn",86,["int","i8"],null],["n_sign_posn",87,["int","i8"],null],["int_p_cs_precedes",88,["int","i8"],null],["int_p_sep_by_space",89,["int","i8"],null],["int_n_cs_precedes",90,["int","i8"],null],["int_n_sep_by_space",91,["int","i8"],null],["int_p_sign_posn",92,["int","i8"],null],["int_n_sign_posn",93,["int","i8"],null]]}],"globals":[[["localeconv.c","posix_lconv"],["const",["struct","lconv"]],true,["list",[["expr",["strLit",[46]]],["expr",["strLit",[]]],["expr",["strLit",[]]],["expr",["strLit",[]]],["expr",["strLit",[]]],["expr",["strLit",[]]],["expr",["strLit",[]]],["expr",["strLit",[]]],["expr",["strLit",[]]],["expr",["strLit",[]]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]],["expr",["intLit","i8","127"]]]]]],"extProtos":[],"constAsserts":[],"fns":[{"sym":[null,"localeconv"],"retTy":["ptr",["struct","lconv"]],"params":[],"variadic":false,"locals":[],"body":["return",["cast",["ptr",["struct","lconv"]],["cast",["ptr",["void"]],["addrOfGlobal",["localeconv.c","posix_lconv"],["const",["struct","lconv"]]]]]]}]}"###

end Musl.All.Src__locale__localeconv
