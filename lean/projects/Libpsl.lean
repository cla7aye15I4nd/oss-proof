import C99
import Libpsl.Code.src.«lookup_string_in_fixed_set.c»
import Libpsl.Code.src.«psl.c»

/-!
# libpsl (`Libpsl`)

The static archive configured with `-Druntime=no` at the revision and patch in
`[upstream.libpsl]` of `lakefile.toml`. The lookup unit carries contracts on
`LookupStringInFixedSet` and `GetUtfMode`. The whole archive is unproved.
-/

namespace Libpsl

/-- Translation unit covered by the lookup statement. -/
def lookupFiles : List C99.TU := [Libpsl.Lookup.lookupTU]

/-- The external declarations and both translation units of the static library. -/
def allFiles : List C99.TU := [Libpsl.Psl.libcABI] ++ lookupFiles ++ [Libpsl.Psl.pslTU]

/-- All public contracts written on `c_fn` declarations. -/
def allContracts : List (C99.FnContract Unit) := Libpsl.Lookup.lookupTUContracts

end Libpsl
