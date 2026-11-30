import C99.Tool
import Zlib.Tool
import Example.Tool
import Libpsl.Tool

/-!
# `lean2c`

The repository's command-line tool: `lean2c <project> emit <dir>`, `emit-abi-check <dir>`,
`check-api <header>`, `check-tcb`. A project is added by listing its `C99.Tool.Project` here.
-/

def main (args : List String) : IO UInt32 :=
  C99.Tool.run [Zlib.Tool.project, Example.Tool.project, Libpsl.Tool.project] args
