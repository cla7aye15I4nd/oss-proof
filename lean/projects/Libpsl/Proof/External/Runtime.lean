import VCGen.Call
import Libpsl.External.Runtime

/-! Proofs that the aggregate matches the exact source-level boundary. -/

namespace Libpsl.External

open C99 Machine C99.Sem

theorem componentSymbols_complete : componentSymbols.Perm runtimeSymbols := by decide

theorem runtimeSymbols_nodup : runtimeSymbols.Nodup := by decide

theorem componentSymbols_nodup : componentSymbols.Nodup := by decide

/-- `initProg` preserves the function-prototype map built from its translation
units. For `Libpsl.allFiles`, each runtime prototype is the explicit
declaration extracted from `libcABI.items`, so this ABI fact follows from the
source program and is not an external-contract assumption. -/
theorem runtimeABI_of_initProg {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) : RuntimeABI prog := by
  have hprotos := (VCGen.Call.initProg_progOfTUs hinit).2.2.1
  exact hprotos

end Libpsl.External
