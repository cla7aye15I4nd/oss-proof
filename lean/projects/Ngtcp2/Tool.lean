import C99.Tool
import Ngtcp2.Safety

namespace Ngtcp2.Tool

private def checkLayout (dir : System.FilePath) : IO UInt32 := do
  let info : C99.Tool.AbiStruct := ⟨"ngtcp2_info", "ngtcp2_info", "ngtcp2_info"⟩
  let unit : C99.Tool.AbiCheckUnit := {
    fileName := "layout.c"
    includes := ["#include <stddef.h>", "#include <ngtcp2/ngtcp2.h>"]
    structs := [info]
    useLeanTy := false }
  match ← C99.Tool.emitAbiChecks (C99.Sem.progOfTUs Ngtcp2.contractedFiles).tags [unit] dir with
  | .ok _ => return 0
  | .error msg => IO.eprintln msg; return 1

def project : C99.Tool.Project where
  name := "ngtcp2"
  files := Ngtcp2.allFiles
  abiCheck := some checkLayout
  audit := {
    name := "ngtcp2"
    root := `Ngtcp2
    proofRoot := `Ngtcp2.Proof
    goal := ``Ngtcp2.Spec.Goal.safety
    proof := `Ngtcp2.Proof.safety
    projectDir := "lean/projects/Ngtcp2"
    statementFiles := ["lean/projects/Ngtcp2/Contract.lean", "lean/projects/Ngtcp2/Safety.lean"]
    statementModules := [`Ngtcp2.Safety]
    maxStatementLoc := 100
    codeFiles := [
      "lean/projects/Ngtcp2.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_version.c.lean",
      "lean/projects/Ngtcp2/Code/lib/includes/ngtcp2/ngtcp2.h.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_acktr.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_addr.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_balloc.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_bbr.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_buf.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_callbacks.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_cc.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_cid.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_conn.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_conn_info.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_conv.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_crypto.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_dcidtr.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_err.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_fmt.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_frame_chain.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_gaptr.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_idtr.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_ksl.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_log.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_map.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_mem.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_objalloc.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_opl.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_path.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_pcg.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_pkt.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_pmtud.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_ppe.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_pq.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_pv.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_qlog.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_range.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_ratelim.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_ringbuf.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_rob.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_rst.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_rtb.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_settings.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_str.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_strm.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_transport_params.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_unreachable.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_vec.c.lean",
      "lean/projects/Ngtcp2/Code/lib/ngtcp2_wf.c.lean"]
    forbiddenTokens := ["ngtcp2_info", "ngtcp2_version", "versionTU"] }

end Ngtcp2.Tool

/-- `lake exe ngtcp2 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Ngtcp2.Tool.project args
