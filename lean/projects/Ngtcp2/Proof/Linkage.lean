import Ngtcp2
import C99.Proof.InitNames
import C99.Proof.LinkageLookup
import Ngtcp2.Proof.LinkageDecls

namespace Ngtcp2.Proof.Linkage

open C99 C99.Sem

private def integerHelpers := [
  "ngtcp2_max_long_long_int", "ngtcp2_max_long_int",
  "ngtcp2_max_int", "ngtcp2_max_short_int",
  "ngtcp2_max_signed_char", "ngtcp2_max_char",
  "ngtcp2_max_unsigned_long_long_int", "ngtcp2_max_unsigned_long_int",
  "ngtcp2_max_unsigned_int", "ngtcp2_max_unsigned_short_int",
  "ngtcp2_max_unsigned_char", "ngtcp2_min_long_long_int",
  "ngtcp2_min_long_int", "ngtcp2_min_int",
  "ngtcp2_min_short_int", "ngtcp2_min_signed_char",
  "ngtcp2_min_char", "ngtcp2_min_unsigned_long_long_int",
  "ngtcp2_min_unsigned_long_int", "ngtcp2_min_unsigned_int",
  "ngtcp2_min_unsigned_short_int", "ngtcp2_min_unsigned_char"]

private def logHelpers := [
  "ngtcp2_fmt_hex_init", "ngtcp2_fmt_hex_signed_init",
  "ngtcp2_fmt_hex_long_int_init", "ngtcp2_fmt_hex_int_init",
  "ngtcp2_fmt_hex_short_int_init", "ngtcp2_fmt_hex_signed_char_init",
  "ngtcp2_fmt_hex_char_init", "ngtcp2_fmt_hexw_init",
  "ngtcp2_fmt_hexw_signed_init", "ngtcp2_fmt_hexw_long_int_init",
  "ngtcp2_fmt_hexw_int_init", "ngtcp2_fmt_hexw_short_int_init",
  "ngtcp2_fmt_hexw_signed_char_init", "ngtcp2_fmt_hexw_char_init",
  "uintw", "bhex",
  "ascii", "ngtcp2_log_event_str"]

private def connHelpers := [
  "ngtcp2_objalloc_ksl_blk_init", "ngtcp2_objalloc_ksl_blk_release",
  "ngtcp2_ksl_blk_nth_key", "ngtcp2_ksl_it_get",
  "ngtcp2_ksl_it_next", "ngtcp2_ksl_it_end",
  "ngtcp2_ksl_it_key", "ngtcp2_ksl_range_compar",
  "ngtcp2_ksl_range_exclusive_compar", "ngtcp2_ksl_uint64_less",
  "ngtcp2_ksl_int64_greater"]

private def helperNames : Nat → List String
  | 5 => ["ngtcp2_get_varint"]
  | 6 | 10 | 11 | 12 => integerHelpers
  | 7 => ["ngtcp2_buf_left"]
  | 13 => "ngtcp2_ringbuf_len" :: integerHelpers
  | 14 => "ngtcp2_get_varint" :: integerHelpers
  | 15 => "ngtcp2_buf_left" :: integerHelpers
  | 16 => ["__bswap_16"] ++ logHelpers ++ ["ngtcp2_vec_end", "ngtcp2_vec_drop"] ++
      integerHelpers ++ ["ngtcp2_get_varint"]
  | 18 => ["ngtcp2_ringbuf_len", "ngtcp2_buf_left"] ++ integerHelpers ++ connHelpers ++ logHelpers ++
      ["ngtcp2_static_ringbuf_pv_ents_init", "ngtcp2_get_varint", "ngtcp2_vec_end", "ngtcp2_vec_drop"]
  | _ => []

def aliases (i : Nat) : Env :=
  (helperNames i).map fun name => (name, i, .typedef s!"#{i}#{name}" .void)

abbrev allAliases := (List.range 19).map aliases

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem aliases_checked : tuFnAliases Ngtcp2.contractedFiles = allAliases := by
  rw [tuFnAliases, decls_eq]
  rw [C99.Proof.LinkageIndex.aliases, index_eq]
  rfl

abbrev Stable (key : String) := allAliases.all (C99.Proof.LinkageLookup.stable key) = true

theorem stable_checked {key : String} (h : Stable key) :
    (tuFnAliases Ngtcp2.contractedFiles).all (C99.Proof.LinkageLookup.stable key) = true := by
  rw [aliases_checked]
  exact h

def scopes := Ngtcp2.contractedFiles.zipIdx.map fun (tu, i) => (scopeTU tu (aliases i), aliases i)

theorem scopes_checked : fnScopes Ngtcp2.contractedFiles = some scopes := by
  unfold fnScopes
  rw [aliases_checked]
  rfl

theorem prog_checked :
    progOfTUs Ngtcp2.contractedFiles = progOfScopedTUs Ngtcp2.contractedFiles (some scopes) := by
  rw [progOfTUs, scopes_checked]

end Ngtcp2.Proof.Linkage
