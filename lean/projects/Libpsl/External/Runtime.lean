import Libpsl
import Libpsl.External.Contracts
import Libpsl.External.Strings
import Libpsl.External.Stdio
import Libpsl.External.Sort

/-! External C-boundary contracts are summarized in `docs/SAFETY.md`, section “libpsl external contracts”. -/

namespace Libpsl.External

open C99 Machine

def runtimePrototypes : List (String × FnSig) :=
  Libpsl.Psl.libcABI.items.filterMap fun
    | .fnProto _ ret name params variadic =>
        some (name, (ret, params.map (·.ty), variadic))
    | _ => none

def runtimeSymbols : List String := runtimePrototypes.map Prod.fst

def nativeAliases : List (String × String) := [("stat", "stat64"), ("fopen", "fopen64")]

def componentSymbols : List String :=
  coveredSymbols ++ Strings.coveredSymbols ++
    Stdio.coveredSymbols ++ Sort.coveredSymbols

def RuntimeABI (prog : Prog) : Prop :=
  prog.fnProtos = (Sem.progOfTUs Libpsl.allFiles).fnProtos

structure RuntimeContracts (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (isOpen : Stdio.OpenStream) : Prop where
  coreLibc : CoreLibcContracts ext
  realloc : ReallocContracts ext
  strings : Strings.StringsContracts ext
  stdio : Stdio.StdioContracts ext isOpen
  sort : Sort.SortContracts prog cfg ext

end Libpsl.External
