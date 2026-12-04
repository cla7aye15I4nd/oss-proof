import Nghttp2
import C99.Proof.InitNames
import Nghttp2.Proof.LinkageDecls

namespace Nghttp2.Proof.Linkage

open C99 C99.Sem

private def integerHelpers := [
  "nghttp2_max_int8", "nghttp2_max_int16", "nghttp2_max_int32", "nghttp2_max_int64",
  "nghttp2_max_uint8", "nghttp2_max_uint16", "nghttp2_max_uint32", "nghttp2_max_uint64",
  "nghttp2_max_size", "nghttp2_min_int8", "nghttp2_min_int16", "nghttp2_min_int32",
  "nghttp2_min_int64", "nghttp2_min_uint8", "nghttp2_min_uint16", "nghttp2_min_uint32",
  "nghttp2_min_uint64", "nghttp2_min_size", "nghttp2_downcase_byte"]

private def helperNames : Nat → List String
  | 7 | 13 | 14 => ["nghttp2_huff_estimate_decode_length"]
  | 8 | 15 | 18 | 19 | 22 => "nghttp2_huff_estimate_decode_length" :: integerHelpers
  | 9 | 10 | 12 | 17 | 20 => integerHelpers
  | 21 => "__bswap_32" :: integerHelpers
  | _ => []

def aliases (i : Nat) : Env :=
  let functions := (helperNames i).map fun name => (name, i, CTy.typedef s!"#{i}#{name}" .void)
  if i == 22 then functions ++ [("VALID_AUTHORITY_CHARS", i, .typedef "#22#VALID_AUTHORITY_CHARS" (.ptr .void))]
  else functions

def unit (i : Nat) (tu : TU) : TU := scopeTU tu (aliases i)

def scopes : List (TU × Env) := Nghttp2.contractedFiles.zipIdx.map fun (tu, i) =>
  (unit i tu, aliases i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Kernel-checked translation-unit scopes for the contracted nghttp2 build. -/
private theorem aliases_checked :
    tuFnAliases Nghttp2.contractedFiles = (List.range Nghttp2.contractedFiles.length).map aliases := by
  rw [tuFnAliases, decls_eq]
  change fnAliasesFromDecls decls = (List.range 23).map aliases
  rw [C99.Proof.LinkageIndex.aliases, index_eq]
  rfl

theorem scopes_checked : fnScopes Nghttp2.contractedFiles = some scopes := by
  unfold fnScopes
  rw [aliases_checked]
  rfl

abbrev files := scopes.map Prod.fst

theorem files_checked : linkTUs Nghttp2.contractedFiles = files := by
  simp [linkTUs, scopes_checked, files]

abbrev prog := progOfScopedTUs Nghttp2.contractedFiles (some scopes)

theorem prog_checked : progOfTUs Nghttp2.contractedFiles = prog := by
  rw [progOfTUs, scopes_checked]

end Nghttp2.Proof.Linkage
