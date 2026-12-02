import C99.Tool
import Nghttp2.Safety

namespace Nghttp2.Tool

private def checkLayout (dir : System.FilePath) : IO UInt32 := do
  let info : C99.Tool.AbiStruct := ⟨"nghttp2_info", "nghttp2_info", "nghttp2_info"⟩
  let unit : C99.Tool.AbiCheckUnit := {
    fileName := "layout.c"
    includes := ["#include <stddef.h>", "#include <nghttp2/nghttp2.h>"]
    structs := [info]
    useLeanTy := false }
  match ← C99.Tool.emitAbiChecks (C99.Sem.progOfTUs Nghttp2.contractedFiles).tags [unit] dir with
  | .ok _ => return 0
  | .error msg => IO.eprintln msg; return 1

def project : C99.Tool.Project where
  name := "nghttp2"
  files := Nghttp2.allFiles
  abiCheck := some checkLayout
  audit := {
    name := "nghttp2"
    root := `Nghttp2
    proofRoot := `Nghttp2.Proof
    goal := ``Nghttp2.Spec.Goal.safety
    proof := `Nghttp2.Proof.safety
    projectDir := "lean/projects/Nghttp2"
    statementFiles := ["lean/projects/Nghttp2/Contract.lean", "lean/projects/Nghttp2/Safety.lean"]
    statementModules := [`Nghttp2.Safety]
    maxStatementLoc := 100
    codeFiles := [
      "lean/projects/Nghttp2.lean",
      "lean/projects/Nghttp2/Code/lib/includes/nghttp2/nghttp2.h.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_version.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_alpn.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_buf.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_callbacks.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_debug.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_extpri.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_frame.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_hd.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_hd_huffman.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_hd_huffman_data.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_helper.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_http.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_map.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_mem.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_option.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_outbound_item.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_pq.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_priority_spec.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_queue.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_ratelim.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_rcbuf.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_session.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_stream.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_submit.c.lean",
      "lean/projects/Nghttp2/Code/lib/nghttp2_time.c.lean",
      "lean/projects/Nghttp2/Code/lib/sfparse.c.lean"]
    forbiddenTokens := ["nghttp2_info", "nghttp2_version", "versionTU"] }

end Nghttp2.Tool

/-- `lake exe nghttp2 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Nghttp2.Tool.project args
