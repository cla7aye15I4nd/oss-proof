import C99.Tool
import Rtmpdump.Safety

namespace Rtmpdump.Tool

def project : C99.Tool.Project where
  name := "rtmpdump"
  files := Rtmpdump.allFiles
  audit := {
    name := "rtmpdump"
    root := `Rtmpdump
    proofRoot := `Rtmpdump.Proof
    goal := ``Rtmpdump.Spec.Goal.safety
    proof := `Rtmpdump.Proof.safety
    projectDir := "lean/projects/Rtmpdump"
    statementFiles := [
      "lean/projects/Rtmpdump/Contract.lean",
      "lean/projects/Rtmpdump/Safety.lean",
      "lean/projects/Rtmpdump/External/Strings.lean"]
    statementModules := [`Rtmpdump.Contract, `Rtmpdump.Safety, `Rtmpdump.External.Strings]
    maxStatementLoc := 240
    codeFiles := [
      "lean/projects/Rtmpdump.lean",
      "lean/projects/Rtmpdump/Code/librtmp/log.h.lean",
      "lean/projects/Rtmpdump/Code/librtmp/log.c.lean",
      "lean/projects/Rtmpdump/Code/librtmp/amf.c.lean",
      "lean/projects/Rtmpdump/Code/librtmp/hashswf.c.lean",
      "lean/projects/Rtmpdump/Code/librtmp/parseurl.c.lean",
      "lean/projects/Rtmpdump/Code/librtmp/rtmp.c.lean"]
    forbiddenTokens := ["RTMP_LogSetOutput", "RTMP_LogSetLevel", "RTMP_LogSetCallback",
      "RTMP_LogGetLevel", "RTMP_debuglevel", "logTU",
      "RTMP_HashSWF", "RTMP_ParsePlaypath", "RTMP_ParseURL", "parseurlTU", "hashswfTU"] }

end Rtmpdump.Tool

/-- `lake exe rtmpdump …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Rtmpdump.Tool.project args
