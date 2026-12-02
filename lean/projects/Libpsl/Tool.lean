import C99.Tool
import Libpsl.Safety

/-! Project tool and trusted-base audit configuration for libpsl. -/

namespace Libpsl.Tool

private def abiCheck (dir : System.FilePath) : IO UInt32 := do
  let structs : List C99.Tool.AbiStruct := ["stat", "timespec"].map fun tag =>
    { tag, refCTy := "struct " ++ tag, leanCTy := "struct " ++ tag }
  let unit : C99.Tool.AbiCheckUnit :=
    { fileName := "abi_check_libpsl.c", structs, useLeanTy := true,
      includes := ["#include <stddef.h>", "#include <sys/stat.h>", "#include <time.h>"] }
  match ← C99.Tool.emitAbiChecks (C99.Sem.progOfTUs Libpsl.allFiles).tags [unit] dir with
  | .error err => IO.eprintln err; return 1
  | .ok fields => IO.println s!"libpsl ABI: {structs.length} structs, {fields} fields"; return 0

def project : C99.Tool.Project where
  name := "libpsl"
  files := Libpsl.allFiles
  abiCheck := some abiCheck
  audit := {
    name := "libpsl"
    root := `Libpsl
    proofRoot := some `Libpsl.Proof
    goal := some ``Libpsl.Spec.Goal.libpsl_safety
    proof := some `Libpsl.Proof.libpsl_safety
    projectDir := "lean/projects/Libpsl"
    statementFiles := ["lean/projects/Libpsl/Contract.lean", "lean/projects/Libpsl/Safety.lean",
      "lean/projects/Libpsl/SequentialSafety.lean", "lean/projects/Libpsl/ConcurrentSafety.lean",
      "lean/projects/Libpsl/External/Contracts.lean", "lean/projects/Libpsl/External/Strings.lean",
      "lean/projects/Libpsl/External/Stdio.lean", "lean/projects/Libpsl/External/Sort.lean",
      "lean/projects/Libpsl/External/Runtime.lean"]
    statementModules := [`Libpsl.Contract, `Libpsl.Safety, `Libpsl.SequentialSafety,
      `Libpsl.ConcurrentSafety, `Libpsl.External.Contracts,
      `Libpsl.External.Strings, `Libpsl.External.Stdio, `Libpsl.External.Sort, `Libpsl.External.Runtime]
    maxStatementLoc := 1150
    codeFiles := ["lean/projects/Libpsl.lean",
      "lean/projects/Libpsl/Code/src/lookup_string_in_fixed_set.c.lean",
      "lean/projects/Libpsl/Code/src/psl.c.lean", "lean/projects/Libpsl/Code/Libc.lean"]
    forbiddenTokens := ["LookupStringInFixedSet", "GetUtfMode", "lookupTU", "dafsa", "DAFSA", "psl", "libpsl"] }

end Libpsl.Tool

/-- `lake exe libpsl …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Libpsl.Tool.project args
