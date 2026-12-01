import C99
import Libpsl.Contract
import Libpsl.Code.src.«lookup_string_in_fixed_set.c»
import Libpsl.Code.src.«psl.c»

/-!
# libpsl (`Libpsl`)

The static archive configured with `-Druntime=no` at the revision and patch in
`[upstream.libpsl]` of `lakefile.toml`. The lookup and `src/psl.c` translation units carry their
source-level memory-safety contracts. The whole-archive statement remains subject to proof.
-/

namespace Libpsl

/-- Translation unit covered by the lookup statement. -/
def lookupFiles : List C99.TU := [Libpsl.Lookup.lookupTU]

/-- The external declarations and both translation units of the static library. -/
def allFiles : List C99.TU := [Libpsl.Psl.libcABI] ++ lookupFiles ++ [Libpsl.Psl.pslTU]

/-- The exported source-level API in this pinned `src/psl.c` translation unit. -/
def publicApiNames : List String :=
  ["psl_is_public_suffix", "psl_is_public_suffix2", "psl_unregistrable_domain",
   "psl_registrable_domain", "psl_load_file", "psl_load_fp", "psl_free", "psl_builtin",
   "psl_suffix_count", "psl_suffix_exception_count", "psl_suffix_wildcard_count",
   "psl_builtin_file_time", "psl_builtin_sha1sum", "psl_builtin_filename",
   "psl_builtin_outdated", "psl_dist_filename", "psl_get_version", "psl_check_version_number",
   "psl_is_cookie_domain_acceptable", "psl_free_string", "psl_str_to_utf8lower", "psl_latest"]

/-- Contracts for the existing lookup statement, retained as a stable proof-facing alias. -/
def lookupContracts : List (C99.FnContract Unit) := Libpsl.Lookup.lookupTUContracts

/-- `src/psl.c` contracts use an API view that identifies this program's built-in context block.
Only definitions whose C linkage is exported belong to the public API surface. -/
def apiContracts : List (C99.FnContract Libpsl.Contract.ApiView) :=
  Libpsl.Psl.pslTUContracts.filter (fun c =>
    Libpsl.Psl.pslTU.items.any fun item =>
      match item with
      | .fnDef f => f.name == c.fnName && f.linkage == .export_
      | _ => false)

theorem apiContracts_cover_publicApiNames : apiContracts.map C99.FnContract.fnName = publicApiNames := rfl
theorem publicApiNames_nodup : publicApiNames.Nodup := by decide

/-- Backward-compatible name used by the lookup-unit proof. -/
structure ContractEntry where
  view : Type
  contract : C99.FnContract view

/-- Every emitted contract. Translation units keep their own view types; this sum wrapper lets
the project inventory include both without erasing the API's typed built-in/stream context. -/
def allContracts : List ContractEntry :=
  lookupContracts.map (fun c => ⟨Unit, c⟩) ++
    Libpsl.Psl.pslTUContracts.map (fun c => ⟨Libpsl.Contract.ApiView, c⟩)

end Libpsl
