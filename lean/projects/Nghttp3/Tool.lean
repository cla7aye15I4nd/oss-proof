import C99.Tool
import Nghttp3.Safety

namespace Nghttp3.Tool

private def checkLayout (dir : System.FilePath) : IO UInt32 := do
  let info : C99.Tool.AbiStruct := ⟨"nghttp3_info", "nghttp3_info", "nghttp3_info"⟩
  let unit : C99.Tool.AbiCheckUnit := {
    fileName := "layout.c"
    includes := ["#include <stddef.h>", "#include <nghttp3/nghttp3.h>"]
    structs := [info, ⟨"nghttp3_vec", "nghttp3_vec", "nghttp3_vec"⟩,
      ⟨"nghttp3_mem", "nghttp3_mem", "nghttp3_mem"⟩,
      ⟨"nghttp3_buf", "nghttp3_buf", "nghttp3_buf"⟩,
      ⟨"nghttp3_settings", "nghttp3_settings", "nghttp3_settings"⟩,
      ⟨"nghttp3_callbacks", "nghttp3_callbacks", "nghttp3_callbacks"⟩]
    useLeanTy := false }
  let unit := { unit with includes := unit.includes ++ [
    "_Static_assert(sizeof(uint64_t) == 8 && (uint64_t)-1 > 0, \"uint64_t width and signedness\");",
    "_Static_assert(sizeof(nghttp3_ssize) == 8 && (nghttp3_ssize)-1 < 0, \"nghttp3_ssize ABI\");",
    "_Static_assert(_Generic(&nghttp3_vec_len, uint64_t (*)(const nghttp3_vec *, size_t): 1, default: 0), \"nghttp3_vec_len ABI\");",
    "_Static_assert(_Generic(&nghttp3_mem_default, const nghttp3_mem *(*)(void): 1, default: 0), \"nghttp3_mem_default ABI\");",
    "_Static_assert(_Generic(&nghttp3_buf_init, void (*)(nghttp3_buf *): 1, default: 0), \"nghttp3_buf_init ABI\");",
    "_Static_assert(_Generic(&nghttp3_buf_free, void (*)(nghttp3_buf *, const nghttp3_mem *): 1, default: 0), \"nghttp3_buf_free ABI\");",
    "_Static_assert(_Generic(&nghttp3_buf_left, size_t (*)(const nghttp3_buf *): 1, default: 0), \"nghttp3_buf_left ABI\");",
    "_Static_assert(_Generic(&nghttp3_buf_len, size_t (*)(const nghttp3_buf *): 1, default: 0), \"nghttp3_buf_len ABI\");",
    "_Static_assert(_Generic(&nghttp3_buf_reset, void (*)(nghttp3_buf *): 1, default: 0), \"nghttp3_buf_reset ABI\");",
    "_Static_assert(_Generic((nghttp3_malloc)0, void *(*)(size_t, void *): 1, default: 0), \"nghttp3_malloc ABI\");",
    "_Static_assert(_Generic((nghttp3_free)0, void (*)(void *, void *): 1, default: 0), \"nghttp3_free ABI\");",
    "_Static_assert(_Generic((nghttp3_calloc)0, void *(*)(size_t, size_t, void *): 1, default: 0), \"nghttp3_calloc ABI\");",
    "_Static_assert(_Generic((nghttp3_realloc)0, void *(*)(void *, size_t, void *): 1, default: 0), \"nghttp3_realloc ABI\");",
    "_Static_assert(_Generic(&nghttp3_version, const nghttp3_info *(*)(int): 1, default: 0), \"nghttp3_version ABI\");",
    "_Static_assert(_Generic(&nghttp3_set_debug_vprintf_callback, void (*)(nghttp3_debug_vprintf_callback): 1, default: 0), \"nghttp3_set_debug_vprintf_callback ABI\");",
    "_Static_assert(_Generic(&nghttp3_strerror, const char *(*)(int): 1, default: 0), \"nghttp3_strerror ABI\");",
    "_Static_assert(_Generic(&nghttp3_err_infer_quic_app_error_code, uint64_t (*)(int): 1, default: 0), \"nghttp3_err_infer_quic_app_error_code ABI\");",
    "_Static_assert(_Generic(&nghttp3_err_is_fatal, int (*)(int): 1, default: 0), \"nghttp3_err_is_fatal ABI\");",
    "_Static_assert(_Generic(&nghttp3_get_uvarint, const uint8_t *(*)(uint64_t *, const uint8_t *): 1, default: 0), \"nghttp3_get_uvarint ABI\");",
    "_Static_assert(_Generic(&nghttp3_get_uvarintlen, size_t (*)(const uint8_t *): 1, default: 0), \"nghttp3_get_uvarintlen ABI\");",
    "_Static_assert(_Generic(&nghttp3_get_varint, const uint8_t *(*)(int64_t *, const uint8_t *): 1, default: 0), \"nghttp3_get_varint ABI\");",
    "_Static_assert(_Generic(&nghttp3_put_uvarint, uint8_t *(*)(uint8_t *, uint64_t): 1, default: 0), \"nghttp3_put_uvarint ABI\");",
    "_Static_assert(_Generic(&nghttp3_put_uvarintlen, size_t (*)(uint64_t): 1, default: 0), \"nghttp3_put_uvarintlen ABI\");",
    "_Static_assert(_Generic(&nghttp3_settings_default_versioned, void (*)(int, nghttp3_settings *): 1, default: 0), \"nghttp3_settings_default_versioned ABI\");",
    "_Static_assert(_Generic(&nghttp3_rcbuf_incref, void (*)(nghttp3_rcbuf *): 1, default: 0), \"nghttp3_rcbuf_incref ABI\");",
    "_Static_assert(_Generic(&nghttp3_rcbuf_decref, void (*)(nghttp3_rcbuf *): 1, default: 0), \"nghttp3_rcbuf_decref ABI\");",
    "_Static_assert(_Generic(&nghttp3_rcbuf_get_buf, nghttp3_vec (*)(const nghttp3_rcbuf *): 1, default: 0), \"nghttp3_rcbuf_get_buf ABI\");",
    "_Static_assert(_Generic(&nghttp3_rcbuf_is_static, int (*)(const nghttp3_rcbuf *): 1, default: 0), \"nghttp3_rcbuf_is_static ABI\");",
    "_Static_assert(_Generic(&nghttp3_check_header_name, int (*)(const uint8_t *, size_t): 1, default: 0), \"nghttp3_check_header_name ABI\");",
    "_Static_assert(_Generic(&nghttp3_check_header_value, int (*)(const uint8_t *, size_t): 1, default: 0), \"nghttp3_check_header_value ABI\");",
    "_Static_assert(_Generic((nghttp3_debug_vprintf_callback)0, void (*)(const char *, va_list): 1, default: 0), \"debug callback ABI\");"] }
  match ← C99.Tool.emitAbiChecks (C99.Sem.progOfTUs Nghttp3.contractedFiles).tags [unit] dir with
  | .ok _ => return 0
  | .error msg => IO.eprintln msg; return 1

def project : C99.Tool.Project where
  name := "nghttp3"
  files := Nghttp3.allFiles
  abiCheck := some checkLayout
  audit := {
    name := "nghttp3"
    root := `Nghttp3
    proofRoot := `Nghttp3.Proof
    goal := ``Nghttp3.Spec.Goal.safety
    proof := `Nghttp3.Proof.safety
    projectDir := "lean/projects/Nghttp3"
    statementFiles := ["lean/projects/Nghttp3/Contract.lean", "lean/projects/Nghttp3/Safety.lean"]
    statementModules := [`Nghttp3.Safety]
    maxStatementLoc := 200
    codeFiles := ["lean/projects/Nghttp3.lean", "lean/projects/Nghttp3/Code/lib/nghttp3_version.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_vec.c.lean", "lean/projects/Nghttp3/Code/lib/nghttp3_mem.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_buf.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_range.h.lean", "lean/projects/Nghttp3/Code/lib/nghttp3_range.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_opl.h.lean", "lean/projects/Nghttp3/Code/lib/nghttp3_opl.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_str.h.lean", "lean/projects/Nghttp3/Code/lib/nghttp3_str.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_conv.h.lean", "lean/projects/Nghttp3/Code/lib/nghttp3_conv.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_debug.c.lean", "lean/projects/Nghttp3/Code/lib/nghttp3_err.c.lean",
      "lean/projects/Nghttp3/Code/lib/includes/nghttp3/nghttp3.h.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_balloc.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_callbacks.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_conn.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_frame.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_gaptr.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_http.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_idtr.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_ksl.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_map.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_objalloc.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_pq.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_qpack.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_qpack_huffman.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_qpack_huffman_data.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_ratelim.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_rcbuf.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_ringbuf.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_settings.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_stream.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_tnode.c.lean",
      "lean/projects/Nghttp3/Code/lib/nghttp3_unreachable.c.lean",
      "lean/projects/Nghttp3/Code/lib/sfparse/sfparse.c.lean"]
    forbiddenTokens := ["nghttp3_info", "nghttp3_version", "versionTU", "nghttp3_debug_vprintf_callback", "debugTU", "errTU", "nghttp3_strerror", "vecTU", "nghttp3_vec", "nghttp3_vec_len", "memTU", "nghttp3_mem", "nghttp3_mem_default", "bufTU", "nghttp3_buf", "nghttp3_buf_init", "rangeTU", "nghttp3_range", "oplTU", "nghttp3_opl", "strTU", "nghttp3_cpymem", "nghttp3_downcase", "convTU", "nghttp3_get_uvarint", "nghttp3_put_uvarint", "settingsTU", "nghttp3_settings", "nghttp3_settings_default_versioned", "ringbufTU", "nghttp3_ringbuf", "nghttp3_ringbuf_init", "rcbufTU", "nghttp3_rcbuf", "nghttp3_rcbuf_incref", "nghttp3_rcbuf_decref", "nghttp3_rcbuf_get_buf", "nghttp3_rcbuf_is_static", "callbacksTU", "nghttp3_callbacks", "ratelimTU", "nghttp3_ratelim", "httpTU", "nghttp3_check_header_name", "nghttp3_check_header_value"] }

/-- The reference object's external functions and the subset declared by the public header. -/
def checkSurface (publicFile exportFile : System.FilePath) : IO UInt32 := do
  let names (path : System.FilePath) : IO (List String) := do
    return (← IO.FS.lines path).toList.filter (!·.isEmpty)
  C99.Tool.checkApi (C99.Sem.progOfTUs Nghttp3.contractedFiles) Nghttp3.contractedFiles Nghttp3.allContracts
    ⟨← names publicFile, ← names exportFile⟩

end Nghttp3.Tool

/-- `lake exe nghttp3 …` -/
def main (args : List String) : IO UInt32 :=
  match args with
  | ["check-surface", publicFile, exportFile] => Nghttp3.Tool.checkSurface publicFile exportFile
  | _ => C99.Tool.main Nghttp3.Tool.project args
