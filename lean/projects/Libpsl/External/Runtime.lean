import Libpsl
import Libpsl.External.Contracts
import Libpsl.External.Strings
import Libpsl.External.Stdio
import Libpsl.External.Sort

/-!
# Complete libpsl Runtime Boundary

This module joins the per-operation boundary contracts for the twenty source
symbols declared by `Code.Libc`.  Symbol names here are C source names; on the
pinned x86-64 glibc ABI, `stat` and `fopen` resolve to `stat64` and `fopen64`.
The project tool separately checks the concrete `stat`/`timespec` layouts
against the host headers.

The aggregate keeps the caller-visible entry requirements in the source
contracts.  The external call domains are component-specific C validity
conditions, including the explicit stream-handle and qsort comparator
obligations; no library input restriction is introduced here.
-/

namespace Libpsl.External

open C99 Machine

/-- Exact function prototypes written in the external ABI translation unit.
This is extracted from its actual `fnProto` items, rather than from
`progOfTUs`, which appends the machine's fallback libc prototypes. -/
def runtimePrototypes : List (String × FnSig) :=
  Libpsl.Psl.libcABI.items.filterMap fun
    | .fnProto _ ret name params variadic =>
        some (name, (ret, params.map (·.ty), variadic))
    | _ => none

/-- The external C source names declared in `Code.Libc`. -/
def runtimeSymbols : List String := runtimePrototypes.map Prod.fst

/-- The pinned glibc ELF symbol aliases; declarations and calls continue to use
the source-level names above. -/
def nativeAliases : List (String × String) := [("stat", "stat64"), ("fopen", "fopen64")]

/-- Exact component coverage assembled by the runtime aggregate. -/
def componentSymbols : List String :=
  coveredSymbols ++ Strings.coveredSymbols ++
    Stdio.coveredSymbols ++ Sort.coveredSymbols

def RuntimeABI (prog : Prog) : Prop :=
  prog.fnProtos = (Sem.progOfTUs Libpsl.allFiles).fnProtos

/-- Whole source-level external boundary for a single initialized program,
pointer configuration, handler, and stream-handle interpretation. -/
structure RuntimeContracts (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (isOpen : Stdio.OpenStream) : Prop where
  coreLibc : CoreLibcContracts ext
  realloc : ReallocContracts ext
  strings : Strings.StringsContracts ext
  stdio : Stdio.StdioContracts ext isOpen
  sort : Sort.SortContracts prog cfg ext

end Libpsl.External
