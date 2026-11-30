import C99
import Libpsl.Code.src.«lookup_string_in_fixed_set.c»

/-!
# libpsl (`Libpsl`)

The part of libpsl this project covers: `src/lookup_string_in_fixed_set.c` at the commit pinned
in `[upstream.libpsl]` of `lakefile.toml`, with `patches/libpsl.patch` (strict-C17 fixes) applied.
Its two public functions, `LookupStringInFixedSet` and `GetUtfMode`, carry contracts. There is no
proof yet.
-/

namespace Libpsl

/-- All translation units of the project. -/
def allFiles : List C99.TU := [Libpsl.Lookup.lookupTU]

/-- All public contracts written on `c_fn` declarations. -/
def allContracts : List (C99.FnContract Unit) := Libpsl.Lookup.lookupTUContracts

end Libpsl
