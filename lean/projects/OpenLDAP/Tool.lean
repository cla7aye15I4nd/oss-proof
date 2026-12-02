import C99.Tool
import OpenLDAP.Safety

namespace OpenLDAP.Tool

def project : C99.Tool.Project where
  name := "openldap"
  files := OpenLDAP.allFiles
  audit := {
    name := "openldap"
    root := `OpenLDAP
    proofRoot := `OpenLDAP.Proof
    goal := ``OpenLDAP.Spec.Goal.safety
    proof := `OpenLDAP.Proof.safety
    projectDir := "lean/projects/OpenLDAP"
    statementFiles := ["lean/projects/OpenLDAP/Contract.lean", "lean/projects/OpenLDAP/Safety.lean"]
    statementModules := [`OpenLDAP.Safety]
    maxStatementLoc := 100
    codeFiles := [
      "lean/projects/OpenLDAP.lean",
      "lean/projects/OpenLDAP/Code/include/lutil_hash.h.lean",
      "lean/projects/OpenLDAP/Code/libraries/liblutil/hash.c.lean"]
    forbiddenTokens := ["lutil_HASHInit", "lutil_HASHUpdate", "lutil_HASHFinal",
      "lutil_HASH64Init", "lutil_HASH64Update", "lutil_HASH64Final", "hashTU"] }

end OpenLDAP.Tool

/-- `lake exe openldap …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main OpenLDAP.Tool.project args
